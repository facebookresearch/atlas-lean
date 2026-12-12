/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.NNReal.Defs
public import MathlibExt.LinearAlgebra.ThreeDVar


/-!
# Strong-constraint four-dimensional variational objective

With positive-definite background and observation covariance matrices, a linear observation
operator, and a nonnegative-valued cost satisfying the strong-constraint defining equation,
one observation time gives the 3D-Var cost. The proof reduces the singleton observation sum,
uses the initial trajectory state, and reverses the observation residual in its quadratic form.
The hypotheses `hB` and `hR` are retained because the source interface states them;
the proof of this identity does not need them.

## Main results

- [MathlibExt.EarthScience.StrongConstraintFourDVarWanted.strongConstraintFourDVarCost_zero_eq_threeDVarCost](https://doi.org/10.1002/qj.49711347812):
  the strong-constraint cost with one observation time equals the 3D-Var cost.

Sources: O. Talagrand and P. Courtier (1987), Section 2,
https://doi.org/10.1002/qj.49711347812;
K. Law, A. Stuart, and K. Zygalakis (2015), Sections 2.3.4 and 3.3,
https://doi.org/10.1007/978-3-319-20325-6;
M. Asch, M. Bocquet, and M. Nodet (2016), Chapter 2,
https://doi.org/10.1137/1.9781611974546.
-/

@[expose] public section

open Matrix
open scoped BigOperators NNReal

namespace MathlibExt.EarthScience.StrongConstraintFourDVarWanted

/-- **Strong-constraint 4D-Var with one observation time is 3D-Var.** With a single observation
time (the index type `Fin (0 + 1)`, so the model family `M : Fin 0 → (Fin n → ℝ) → (Fin n → ℝ)`
is empty), positive-definite background and observation covariances (`hB : B.PosDef` and
`hR : ∀ k, (R k).PosDef`) and a linear observation operator, `H 0 x = Hm *ᵥ x` for a matrix
`Hm`, every `J` with values in `ℝ≥0` satisfying the defining equation of the strong-constraint
4D-Var cost (`strongConstraintFourDVarCost`) equals the 3D-Var cost:
`J x₀ = MathlibExt.LinearAlgebra.ThreeDVar.Cost B (R 0) Hm xb (y 0) x₀` for every `x₀`. The
hypotheses `hB` and `hR` are kept because the source states them; the proof does not use them.

Sources: O. Talagrand and P. Courtier (1987), Section 2,
https://doi.org/10.1002/qj.49711347812;
K. Law, A. Stuart, and K. Zygalakis (2015), Sections 2.3.4 and 3.3,
https://doi.org/10.1007/978-3-319-20325-6;
M. Asch, M. Bocquet, and M. Nodet (2016), Chapter 2,
https://doi.org/10.1137/1.9781611974546. -/
public theorem strongConstraintFourDVarCost_zero_eq_threeDVarCost
    (n : ℕ) (m : Fin (0 + 1) → ℕ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (R : (k : Fin (0 + 1)) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (xb : Fin n → ℝ) (y : (k : Fin (0 + 1)) → Fin (m k) → ℝ)
    (M : Fin 0 → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (k : Fin (0 + 1)) → (Fin n → ℝ) → (Fin (m k) → ℝ))
    (hB : B.PosDef) (hR : ∀ k : Fin (0 + 1), (R k).PosDef)
    (Hm : Matrix (Fin (m 0)) (Fin n) ℝ) (hH : ∀ x, H 0 x = Hm *ᵥ x)
    (J : (Fin n → ℝ) → ℝ≥0)
    (hJ : ∀ x₀ : Fin n → ℝ,
      let x : Fin (0 + 1) → (Fin n → ℝ) := Fin.induction x₀ M
      (J x₀ : ℝ) =
        (1 / 2 : ℝ) * ((x₀ - xb) ⬝ᵥ (B⁻¹ *ᵥ (x₀ - xb))) +
        (1 / 2 : ℝ) * ∑ k : Fin (0 + 1),
          (y k - H k (x k)) ⬝ᵥ ((R k)⁻¹ *ᵥ (y k - H k (x k))))
    (x₀ : Fin n → ℝ) :
    (J x₀ : ℝ) = MathlibExt.LinearAlgebra.ThreeDVar.Cost B (R 0) Hm xb (y 0) x₀ := by
  have _ := And.intro hB hR
  rw [hJ x₀]
  dsimp only
  rw [Fin.sum_univ_one]
  have hx : Fin.induction x₀ M (0 : Fin (0 + 1)) = x₀ := Fin.induction_zero _ _
  rw [hx, hH]
  unfold MathlibExt.LinearAlgebra.ThreeDVar.Cost
  rw [← neg_sub (Hm *ᵥ x₀) (y 0), Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]
  ring

end MathlibExt.EarthScience.StrongConstraintFourDVarWanted
