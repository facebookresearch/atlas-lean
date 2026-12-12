/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NoisyContactSIS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Approximate stationary density for OU fluctuations of the SIS contact rate

The formula is the solution of the approximate Fokker–Planck closure, not an exact
invariant marginal for the two-dimensional colored-noise system.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.2 and Appendix A.
-/

@[expose] public section

open Real Set

namespace Domains.Biology.Epidemiology.NoisyContactSIS

/-- The three coefficients `A`, `B`, and `P` used in the stationary OU closure formula.

Derived here: they are bundled into a single record for the algebraic identities.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (19). -/
structure OUCoefficients where
  A : ℝ
  B : ℝ
  P : ℝ

/-- Compute the OU coefficients from `R₀`, relative variance, and relative correlation time.
The inputs in the stationary-density calculation have `R > 1`, `q > 0`, and `a > 0`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (19). -/
noncomputable def ouCoefficients (R q a : ℝ) : OUCoefficients :=
  { A := a / (1 + a), B := R / (R - 1), P := 2 * (1 + a) / (R / (R - 1) * q) }

/-- The leading coefficient of the quadratic in the OU stationary density.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (18b). -/
noncomputable def OUCoefficients.G (c : OUCoefficients) : ℝ := c.A ^ 2 * c.B ^ 2 + c.A * c.B + 1

/-- The negated linear coefficient of the quadratic in the OU stationary density.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (18b). -/
noncomputable def OUCoefficients.D (c : OUCoefficients) : ℝ :=
  c.A + c.A * c.B + 2 * c.A ^ 2 * c.B + 2

/-- The constant coefficient of the quadratic in the OU stationary density.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (18b). -/
noncomputable def OUCoefficients.F (c : OUCoefficients) : ℝ := c.A ^ 2 + c.A + 1

/-- The quadratic `Gx²-Dx+F` in the OU density.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equations (17)–(18b). -/
noncomputable def OUCoefficients.quadratic (c : OUCoefficients) (x : ℝ) : ℝ :=
  c.G * x ^ 2 - c.D * x + c.F

/-- The negated discriminant `4 G F - D²` of the OU quadratic.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (18b). -/
noncomputable def OUCoefficients.absDiscriminant (c : OUCoefficients) : ℝ := 4 * c.G * c.F - c.D ^ 2

/-- The discriminant magnitude factors as `3 (A (B-1))²`.

Derived here by expanding the coefficients in (18b).

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (18b). -/
theorem ou_absDiscriminant_eq (c : OUCoefficients) :
    c.absDiscriminant = 3 * (c.A * (c.B - 1)) ^ 2 := by
  unfold OUCoefficients.absDiscriminant OUCoefficients.G OUCoefficients.D OUCoefficients.F
  ring

/-- In the endemic OU domain `R > 1` and `a > 0`, the quadratic has negative discriminant.

Derived here from the factorization of the negated discriminant.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equations (18b)–(19). -/
theorem ou_absDiscriminant_pos {R a : ℝ} (hR : 1 < R) (ha : 0 < a) (q : ℝ) :
    0 < (ouCoefficients R q a).absDiscriminant := by
  have hA : 0 < a / (1 + a) := div_pos ha (by linarith)
  have hB : 0 < R / (R - 1) - 1 := by
    have h : 1 < R / (R - 1) := (lt_div_iff₀ (sub_pos.2 hR)).2 (by linarith)
    linarith
  rw [ou_absDiscriminant_eq]
  exact mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hA hB))

/-- The closure quadratic is positive at every `x ≠ 1`, for any of the algebraic coefficients.

Derived here by completing the square in the factors `1-x` and `A(1-Bx)`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (18b) and (A16). -/
theorem ou_quadratic_pos (c : OUCoefficients) {x : ℝ} (hx : x ≠ 1) : 0 < c.quadratic x := by
  let y := 1 - x
  let w := c.A * (1 - c.B * x)
  have he : c.quadratic x = (w + y / 2) ^ 2 + 3 * y ^ 2 / 4 := by
    unfold OUCoefficients.quadratic OUCoefficients.G OUCoefficients.D OUCoefficients.F
    dsimp [y, w]
    ring
  have hy : 0 < y ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [he]
  nlinarith [sq_nonneg (w + y / 2)]

/-- The normalized colored-noise closure coefficient (before it is multiplied by the
square of the diffusion amplitude). This is the finite sum in (A16) written explicitly.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, equation (A16). -/
noncomputable def ouClosure (R a x : ℝ) : ℝ :=
  let w := (a / (1 + a)) * (1 - (R / (R - 1)) * x) / (1 - x)
  (1 + w + w ^ 2) / (2 * (1 + a))

/-- Multiplying the OU closure coefficient by `2 (1+a) (1-x)²` gives the quadratic.

Derived here by clearing the two denominators of the finite closure sum.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (18b) and (A16). -/
theorem ou_closure_mul_eq_quadratic (R q : ℝ) {a x : ℝ} (ha : 1 + a ≠ 0) (hx : x ≠ 1) :
    2 * (1 + a) * (1 - x) ^ 2 * ouClosure R a x = (ouCoefficients R q a).quadratic x := by
  have h := sub_ne_zero.mpr hx.symm
  unfold ouClosure OUCoefficients.quadratic OUCoefficients.G OUCoefficients.D OUCoefficients.F
  dsimp only [ouCoefficients]
  generalize (a / (1 + a)) = A
  generalize (R / (R - 1)) = B
  field_simp
  ring

/-- At zero relative correlation time the closure coefficient is one half, the
Stratonovich coefficient. This is the coefficient identity, not a claim about raw densities.

Derived here by setting `a=0` in the finite closure sum.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, Appendix A, (A4) and (A16). -/
theorem ouClosure_at_zero_correlation (R x : ℝ) : ouClosure R 0 x = 1 / 2 := by
  norm_num [ouClosure]

/-- The derivative integral underlying the OU density splits into an `x⁻¹` term,
a logarithmic derivative of the quadratic, and a reciprocal quadratic term.

Derived here by partial fractions, using the coefficients in (18b).

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (17)–(19) and (A8). -/
theorem ou_partial_fraction (c : OUCoefficients) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - c.B * x) / (x * c.quadratic x) =
      1 / (c.F * x) - (2 * c.G * x - c.D) / (2 * c.F * c.quadratic x) +
        (c.D - 2 * c.B * c.F) / (2 * c.F * c.quadratic x) := by
  have hq := (ou_quadratic_pos c hx.2.ne).ne'
  have hf : c.F ≠ 0 := by
    unfold OUCoefficients.F
    have h := sq_nonneg (c.A + 1 / 2)
    linarith
  have hx' := hx.1.ne'
  field_simp
  unfold OUCoefficients.quadratic
  ring

/-- Completing the square gives the change of variable used in the reciprocal-quadratic
arctangent integral.

Derived here by clearing `sqrt(4GF-D²)` and expanding the square.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, (17)–(18b). -/
theorem ou_arctan_change (c : OUCoefficients) (hΔ : 0 < c.absDiscriminant) (x : ℝ) :
    1 + ((2 * c.G * x - c.D) / Real.sqrt c.absDiscriminant) ^ 2 =
      4 * c.G * c.quadratic x / c.absDiscriminant := by
  rw [div_pow, Real.sq_sqrt hΔ.le]
  have hne := hΔ.ne'
  field_simp
  unfold OUCoefficients.absDiscriminant OUCoefficients.quadratic
  ring

/-- The unnormalized approximate OU stationary density on `(0,1)`, as a function of
`R₀`, relative variance `q`, and relative correlation time `a`.

Source: Mamis and Farazmand, <https://arxiv.org/abs/2307.06866v1>, §3.2, equations (17)–(19). -/
noncomputable def ouShape (R q a x : ℝ) : ℝ :=
  let c := ouCoefficients R q a
  let Q₁ := c.P / c.F - 1
  let Q₂ := -c.P / (2 * c.F) - 1
  let Q₃ := c.P * (c.D - 2 * c.B * c.F) / (c.F * Real.sqrt c.absDiscriminant)
  x ^ Q₁ * (1 - x) * c.quadratic x ^ Q₂ *
    Real.exp (Q₃ * Real.arctan ((2 * c.G * x - c.D) / Real.sqrt c.absDiscriminant))

end Domains.Biology.Epidemiology.NoisyContactSIS
