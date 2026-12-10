/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Poincaré duality algebras, hard Lefschetz and Hodge–Riemann

Following K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*,
Ann. of Math. 188 (2018), Section 7.1: a commutative `ℝ`-algebra `R` graded by subspaces
`A q`, `q : ℕ`, together with a linear functional `deg : R → ℝ`, is a *Poincaré duality algebra
of dimension `r`* if the grading is multiplicative, every `A q` is finite dimensional, `A q = 0`
for `q > r`, `deg` vanishes off `A r`, and for every `q ≤ r` the pairing
`A q × A (r - q) → ℝ`, `(a, b) ↦ deg (a b)`, has trivial left kernel.

For `ℓ ∈ R` (in practice `ℓ ∈ A 1`), the algebra satisfies the *hard Lefschetz property*
`HL(ℓ)` if multiplication by `ℓ ^ (r - 2 q)` is a bijection `A q → A (r - q)` for every
`q ≤ r / 2`, and the *Hodge–Riemann relations* `HR(ℓ)` if for every `q ≤ r / 2` the form
`(a, b) ↦ (-1) ^ q deg (a ℓ ^ (r - 2 q) b)` is positive definite on the primitive subspace
`{a ∈ A q | ℓ ^ (r - 2 q + 1) a = 0}`.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **Poincaré duality algebra of dimension `r`** (Adiprasito, Huh and Katz, *Hodge theory for
combinatorial geometries*, Ann. of Math. 188 (2018), Definition 7.1). The subspaces `A q` grade
`R` as an internal direct sum, `1 ∈ A 0`, `A p * A q ⊆ A (p + q)`, every `A q` is finite
dimensional, `A q = 0` for `q > r`, the functional `deg` vanishes on `A q` for `q ≠ r`, and for
every `q ≤ r` an element `a ∈ A q` with `deg (a b) = 0` for all `b ∈ A (r - q)` is zero. -/
structure IsPoincareDualityAlgebra (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) :
    Prop where
  isInternal : DirectSum.IsInternal A
  one_mem : (1 : R) ∈ A 0
  mul_mem : ∀ {p q : ℕ} {a b : R}, a ∈ A p → b ∈ A q → a * b ∈ A (p + q)
  finiteDimensional : ∀ q, FiniteDimensional ℝ (A q)
  eq_bot_of_lt : ∀ q, r < q → A q = ⊥
  deg_eq_zero : ∀ q, q ≠ r → ∀ a ∈ A q, deg a = 0
  eq_zero_of_deg_mul : ∀ q, q ≤ r → ∀ a ∈ A q, (∀ b ∈ A (r - q), deg (a * b) = 0) → a = 0

/-- **Hard Lefschetz property `HL(ℓ)`** (Adiprasito, Huh and Katz, *Hodge theory for
combinatorial geometries*, Ann. of Math. 188 (2018), Definition 7.4 (1)). For every `q` with
`2 q ≤ r`, every `b ∈ A (r - q)` is `ℓ ^ (r - 2 q) a` for exactly one `a ∈ A q`. -/
def HardLefschetz (A : ℕ → Submodule ℝ R) (r : ℕ) (ℓ : R) : Prop :=
  ∀ q, 2 * q ≤ r → ∀ b ∈ A (r - q), ∃! a : R, a ∈ A q ∧ ℓ ^ (r - 2 * q) * a = b

/-- **Hodge–Riemann relations `HR(ℓ)`** (Adiprasito, Huh and Katz, *Hodge theory for
combinatorial geometries*, Ann. of Math. 188 (2018), Definition 7.4 (2)). For every `q` with
`2 q ≤ r` and every nonzero `a ∈ A q` with `ℓ · ℓ ^ (r - 2 q) a = 0`,
`(-1) ^ q deg (a ℓ ^ (r - 2 q) a) > 0`. -/
def HodgeRiemann (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) : Prop :=
  ∀ q, 2 * q ≤ r → ∀ a ∈ A q, a ≠ 0 → ℓ * (ℓ ^ (r - 2 * q) * a) = 0 →
    0 < (-1 : ℝ) ^ q * deg (a * (ℓ ^ (r - 2 * q) * a))

/-- **The Hodge–Riemann form** (Adiprasito, Huh and Katz, *Hodge theory for combinatorial
geometries*, Ann. of Math. 188 (2018), Definition 7.3 (2)). The bilinear form
`Q(a, b) = (-1) ^ q deg (a ℓ ^ (r - 2 q) b)` on `A q`. -/
def hodgeRiemannForm (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) (q : ℕ) :
    LinearMap.BilinForm ℝ (A q) :=
  LinearMap.mk₂ ℝ (fun a b => (-1 : ℝ) ^ q * deg ((a : R) * (ℓ ^ (r - 2 * q) * (b : R))))
    (fun a a' b => by simp [add_mul, mul_add])
    (fun c a b => by simp [mul_left_comm])
    (fun a b b' => by simp [mul_add])
    (fun c a b => by simp [mul_left_comm])

end MathlibExt.RingTheory.PoincareDuality
