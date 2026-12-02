/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import CSLibExt.MachineLearning.Regression.NuSVR
public import MathlibExt.Probability.Statistics.SampleStandardize

/-!
# Relative cell-type deconvolution by linear ν-support vector regression

Rows of the signature matrix are genes and columns are reference cell types, so a fraction vector
`p` reconstructs the mixture as `B *ᵥ p`. Standardize the bulk expression profile across genes
and the signature matrix across all entries at once. Both the ν-SVR fits and their reconstruction
scores use these standardized data. The intercept belongs to the regression but not to the
reported relative fractions or the reconstruction. Signature construction is not part of the fit.

Newman et al., “Robust enumeration of cell subsets from tissue expression profiles”, Nature
Methods 12 (2015), 453–457, Online Methods, “Support vector regression (SVR)”,
doi:10.1038/nmeth.3337, specify zero mean and unit variance. Here the sample deviation uses
the divisor `n−1`, as in R's `sd`; the zero-deviation convention below totalizes that operation.
-/

@[expose] public section

namespace Domains.Biology.Omics.NuSVRDeconvolution

open Cslib.MachineLearning NuSVR
open MathlibExt.Probability.FiniteProbability (sampleZScore sampleZScoreMatrix
  sampleZScore_add_const sampleZScore_const)

noncomputable section

variable {G K : ℕ}

/-- The relative-mode CIBERSORT estimator for a raw gene-by-type matrix `B`, raw bulk profile
`m`, `G > 0` genes and cost `C > 0`. Let `Z_i = (x_i − μ)/√(∑ j, (x_j − μ)²/(n−1))`,
where `μ = (∑ j, x_j)/n`. Set `y = Z(m)` across genes and `X = Z(B)` over all `G·K` entries
with one common mean and deviation, not one per column. Zero deviation gives zero scores
(including a singleton); a constant profile or signature gives no estimate.

For `ν = 1/4, 1/2, 3/4`, minimize `½∑ k, w_k² + Cνε + (C/G)∑ g, max(|y_g − (Xw)_g − b| − ε, 0)`
over `(w,b,ε)` with `ε ≥ 0`. Put `s = ∑ k, max(w_k, 0)`; discard fits with `s = 0` and let
`p_k = max(w_k, 0)/s` otherwise. Return the first surviving `p` minimizing `∑ g, (y_g − (Xp)_g)²`
(equivalently RMSE), or `none` if every fit is discarded. -/
def deconvolve (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C : ℝ) (hG : 0 < G) (hC : 0 < C) :
    Option (Fin K → ℝ) :=
  let X := sampleZScoreMatrix B
  let y := sampleZScore m
  selectFractions (LeastSquares.rss X y) [1 / 4, 1 / 2, 3 / 4] fun ν ↦
    if hν : 0 < ν then (exists_optimal_fit X y hG hC hν).choose.1 else 0

/-- Suppose `G > 0`, `C > 0`, and for each `ν ∈ {1/4, 1/2, 3/4}` the supplied fit `x ν` has
nonnegative width and minimizes the reduced objective over nonnegative widths for the jointly
standardized signature and separately standardized profile. Selecting from those slopes by the
standardized residual sum of squares gives exactly `deconvolve`, regardless of the choices of
intercepts and widths. There is no hypothesis on `x` outside the grid. -/
theorem deconvolve_eq_selectFractions (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C : ℝ)
    (hG : 0 < G) (hC : 0 < C) (x : ℝ → Fit K)
    (hx : ∀ ν ∈ ([1 / 4, 1 / 2, 3 / 4] : List ℝ), 0 ≤ (x ν).2.2 ∧
      IsMinOn (reducedObjective (sampleZScoreMatrix B) (sampleZScore m) C ν)
        {z | 0 ≤ z.2.2} (x ν)) :
    deconvolve B m C hG hC = selectFractions (LeastSquares.rss (sampleZScoreMatrix B)
      (sampleZScore m)) [1 / 4, 1 / 2, 3 / 4] (fun ν ↦ (x ν).1) := by
  let X := sampleZScoreMatrix B
  let y := sampleZScore m
  let w (ν : ℝ) : Fin K → ℝ :=
    if h : 0 < ν then (exists_optimal_fit X y hG hC h).choose.1 else 0
  have hw (ν : ℝ) (hν : ν ∈ ([1 / 4, 1 / 2, 3 / 4] : List ℝ)) : w ν = (x ν).1 := by
    have h : 0 < ν := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hν
      rcases hν with rfl | rfl | rfl <;> norm_num
    dsimp only [w]
    rw [dite_eq_left h]
    obtain ⟨he, hm⟩ := (exists_optimal_fit X y hG hC h).choose_spec
    exact optimal_slopes_unique hC.le he (hx ν hν).1 hm (hx ν hν).2
  change selectFractions _ _ w = _
  unfold selectFractions
  congr 1
  exact List.filterMap_congr fun ν hν ↦ congrArg fractions (hw ν hν)

/-- For `G > 0`, `C > 0` and any raw matrix, profile and real offset `c`, replacing every
`m_g` by `m_g + c` leaves the entire estimate unchanged, including failure. -/
theorem deconvolve_add_const_response (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (c C : ℝ)
    (hG : 0 < G) (hC : 0 < C) : deconvolve B (fun g ↦ m g + c) C hG hC =
      deconvolve B m C hG hC := by
  simp only [deconvolve, sampleZScore_add_const]

/-- For any raw inputs with `G > 0` and `C > 0`, if either the response is constant across
genes or all entries of the signature matrix are equal, the estimator returns `none`. -/
theorem deconvolve_eq_none_of_constant (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C : ℝ)
    (hG : 0 < G) (hC : 0 < C)
    (h : (∃ c, ∀ g, m g = c) ∨ (∃ c, ∀ g k, B g k = c)) : deconvolve B m C hG hC = none := by
  rcases h with ⟨c, hm⟩ | ⟨c, hB⟩
  · have hy : sampleZScore m = 0 := (congrArg sampleZScore (funext hm)).trans (sampleZScore_const c)
    rw [deconvolve_eq_selectFractions _ _ _ _ _ (fun _ ↦ 0)]
    · rw [selectFractions_eq_none_iff]; simp
    · intro ν hν
      have hn : 0 ≤ ν := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hν
        rcases hν with rfl | rfl | rfl <;> norm_num
      rw [hy]
      refine ⟨le_rfl, isMinOn_iff.mpr fun z hz ↦ ?_⟩
      have he : 0 ≤ z.2.2 := hz
      simp only [reducedObjective, Prod.fst_zero, Prod.snd_zero, NuSVR.residual, Matrix.mulVec_zero,
        Pi.zero_apply, sub_zero, penalty, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
        zero_div, mul_zero, add_zero, tubeLoss, abs_zero, max_self]
      positivity
  · have hz : sampleZScoreMatrix B = 0 := by
      have hc : Function.uncurry B = fun _ ↦ c := funext fun ⟨g,k⟩ ↦ hB g k
      ext g k
      simp only [sampleZScoreMatrix, Matrix.of_apply, hc, sampleZScore_const, Pi.zero_apply,
        Matrix.zero_apply]
    unfold deconvolve
    rw [hz, selectFractions_eq_none_iff]
    intro ν hν k
    have hn : 0 < ν := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hν
      rcases hν with rfl | rfl | rfl <;> norm_num
    rw [dite_eq_left hn]
    obtain ⟨he, hm⟩ := (exists_optimal_fit (0 : Matrix (Fin G) (Fin K) ℝ) (sampleZScore m)
      hG hC hn).choose_spec
    obtain ⟨d, _, _, hw⟩ := exists_dual_certificate hC.le he hm
    rw [hw]
    simp [dualWeight]

end

end Domains.Biology.Omics.NuSVRDeconvolution
