import Mathlib

/-!
Question 15, first clause, arXiv:2610.22248v1, §2.2.2, p. 22.
Definitions adapted from trureturing, Apache-2.0, revision
5946c2135a8058501e3e5253290a7f766ae1443c, PrincipalNilGraph.lean.
-/

universe u v w

/-- The arrow from i to j records a nonzero coefficient of the square of b i. -/
def Q15.edge {K : Type u} {V : Type v} {ι : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (b : Module.Basis ι K V) (i j : ι) : Prop :=
  b.repr (μ (b i) (b i)) j ≠ 0

/-- A directed walk may repeat vertices. -/
def Q15.Walk {ι : Type w} (E : ι → ι → Prop) (n : ℕ) (a z : ι) : Prop :=
  let _ : Quiver ι := ⟨fun a z => PLift (E a z)⟩
  ∃ p : Quiver.Path a z, p.length = n

/-- Acyclicity excludes every positive-length closed directed walk, including loops. -/
def Q15.Acyclic {ι : Type w} (E : ι → ι → Prop) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a, ¬ Q15.Walk E n a a

/-- The principal power with exponent n+1; at n=0 the value is x. -/
def Q15.principalIter {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (x : V) (n : ℕ) : V :=
  (fun y => μ y x)^[n] x

def wishpool_target_prop : Prop :=
  ∀ (K : Type u) (V : Type v) (ι : Type w)
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (b : Module.Basis ι K V),
    (∀ i j, i ≠ j → μ (b i) (b j) = 0) →
    ((∀ x, ∃ n, Q15.principalIter μ x n = 0) ↔ Q15.Acyclic (Q15.edge μ b))
