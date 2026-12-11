/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual


public section

/-!
# Estimable linear functions of fixed-design coefficients

`WantedExt.Probability.EstimableLinearFunction.IsEstimable` asks for one fixed linear
combination of the response that is unbiased for every coefficient vector.
A private helper exchanges integration with the finite dot product for a coordinatewise
integrable response.

## Main results

* `WantedExt.Probability.EstimableLinearFunction.estimableLinearFunction` proves the row-space
  criterion and its equivalent formulation in terms of equal fitted means, assuming probability
  measures, coordinatewise integrability, and the fixed-design mean equation.

## References

G. W. Oehlert, *A First Course in Design and Analysis of Experiments*, Appendix A.6,
"Estimable Functions," pp. 576–577, https://users.stat.umn.edu/~gary/book/fcdae.pdf;
R. V. Lenth, "Estimability Tools for Package Developers," *The R Journal* 7(1), 2015,
pp. 197–198, "General results," https://journal.r-project.org/articles/RJ-2015-016/RJ-2015-016.pdf.
-/

open MeasureTheory
open scoped Matrix

namespace WantedExt.Probability.EstimableLinearFunction

open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

noncomputable def IsEstimable {n p : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : (Fin p → ℝ) → Measure Ω)
    (Y : Ω → Fin n → ℝ) (c : Fin p → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∀ β, ∫ ω, w ⬝ᵥ Y ω ∂(μ β) = c ⬝ᵥ β

private theorem integral_dotProduct {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → Fin n → ℝ)
    (hY : ∀ i, Integrable (fun ω ↦ Y ω i) μ) (w : Fin n → ℝ) :
    ∫ ω, w ⬝ᵥ Y ω ∂μ = w ⬝ᵥ vectorMean μ Y := by
  simp only [dotProduct, vectorMean]
  rw [integral_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)]
  simp only [integral_const_mul]

/-- **Row-space criterion for estimable linear functions.** Let `X` be a fixed real `n`-by-`p`
design matrix and let `Y` be a random response vector whose mean under the coefficient vector
`β` is `X *ᵥ β` for every `β`. The linear function `c ⬝ᵥ β` is estimable — one fixed weight
vector `w` gives `E[w ⬝ᵥ Y] = c ⬝ᵥ β` for every `β` — if and only if `Xᵀ *ᵥ w = c` for some
`w`, that is, `c` lies in the row space of `X`. This holds if and only if any two coefficient
vectors with the same mean vector give the same value of `c ⬝ᵥ β`. Finiteness is through
`Fin n` and `Fin p`; each `μ β` is a probability measure and `Y` is coordinatewise integrable.

Sources: G. W. Oehlert, *A First Course in Design and Analysis of Experiments*, Appendix A.6,
"Estimable Functions," pp. 576–577, https://users.stat.umn.edu/~gary/book/fcdae.pdf;
R. V. Lenth, "Estimability Tools for Package Developers," *The R Journal* 7(1), 2015,
pp. 197–198, "General results," https://journal.r-project.org/articles/RJ-2015-016/RJ-2015-016.pdf. -/
public theorem estimableLinearFunction {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (c : Fin p → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : (Fin p → ℝ) → Measure Ω)
    (Y : Ω → Fin n → ℝ)
    (hμ : ∀ β, IsProbabilityMeasure (μ β))
    (hY : ∀ β i, Integrable (fun ω ↦ Y ω i) (μ β))
    (hmean : ∀ β, vectorMean (μ β) Y = X *ᵥ β) :
    (IsEstimable μ Y c ↔ ∃ w : Fin n → ℝ, Xᵀ *ᵥ w = c) ∧
    ((∃ w : Fin n → ℝ, Xᵀ *ᵥ w = c) ↔
      ∀ β γ : Fin p → ℝ, X *ᵥ β = X *ᵥ γ → c ⬝ᵥ β = c ⬝ᵥ γ)
    := by
  have hweighted (w : Fin n → ℝ) (β : Fin p → ℝ) :
      ∫ ω, w ⬝ᵥ Y ω ∂(μ β) = (Xᵀ *ᵥ w) ⬝ᵥ β := by
    rw [@integral_dotProduct n Ω _ (μ β) Y (hY β), hmean β,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  constructor
  · simp only [IsEstimable]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, dotProduct_eq _ _ fun β ↦ (hweighted w β).symm.trans (hw β)⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, fun β ↦ (hweighted w β).trans (congrArg (fun v ↦ v ⬝ᵥ β) hw)⟩
  · constructor
    · rintro ⟨w, rfl⟩ β γ hfit
      simpa only [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] using
        congrArg (fun v ↦ w ⬝ᵥ v) hfit
    · intro h
      let L := X.mulVecLin
      have hc : dotProductEquiv ℝ (Fin p) c ∈ (LinearMap.ker L).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro v hv
        change c ⬝ᵥ v = 0
        have hx : X *ᵥ v = X *ᵥ 0 :=
          (LinearMap.mem_ker.mp hv).trans (Matrix.mulVec_zero X).symm
        simpa only [dotProduct_zero] using h v 0 hx
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker L] at hc
      obtain ⟨φ, hφ⟩ := hc
      obtain ⟨w, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective φ
      refine ⟨w, dotProduct_eq _ _ fun β ↦ ?_⟩
      have heq := LinearMap.congr_fun hφ β
      change w ⬝ᵥ (X *ᵥ β) = c ⬝ᵥ β at heq
      simpa only [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] using heq

end WantedExt.Probability.EstimableLinearFunction
