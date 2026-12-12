/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Geometry.Euclidean.Basic

/-! # Quadratic Wasserstein barycenters of point masses -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QuadraticTransport

open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)

/-- For a Borel probability on a second-countable metric space, its quadratic transport cost
to the unit mass at `a` is the integral of squared distance to `a`, possibly infinity.

Sources: Kim, Pass and Schneider, discussion of Dirac layers after Definition 3.3,
https://doi.org/10.2140/paa.2020.2.581; the fixed-target coupling calculation is derived here. -/
theorem transportCost_two_dirac_right {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : ProbabilityMeasure E) (a : E) :
    transportCost 2 μ ⟨Measure.dirac a, inferInstance⟩ =
      ∫⁻ x, ENNReal.ofReal (dist a x ^ 2) ∂(μ : Measure E) := by
  let δ : ProbabilityMeasure E := ⟨Measure.dirac a, inferInstance⟩
  have hm : Measurable (fun x : E ↦ ENNReal.ofReal (dist a x ^ 2)) := by fun_prop
  have cost (π : ProbabilityMeasure (E × E)) (h : IsCoupling μ δ π) :
      (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E))) =
        ∫⁻ x, ENNReal.ofReal (dist a x ^ 2) ∂(μ : Measure E) := by
    have ha : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = a := by
      apply ae_of_ae_map (p := fun x ↦ x = a) measurable_snd.aemeasurable
      rw [← h.2]
      change ∀ᵐ y ∂Measure.dirac a, y = a
      rw [ae_dirac_eq]
      rfl
    rw [h.1, lintegral_map hm measurable_fst]
    apply lintegral_congr_ae
    filter_upwards [ha] with z hz
    rw [hz, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), Real.rpow_two,
      dist_comm]
  apply le_antisymm
  · exact (transportCost_le_of_isCoupling (isCoupling_prod μ δ)).trans_eq
      (cost _ (isCoupling_prod μ δ))
  · exact le_iInf₂ fun π h ↦ (cost π h).ge

/-- With a finite family of point masses in a second-countable real inner product space and
nonnegative weights of sum one, the point mass at their affine combination minimizes the
weighted squared Wasserstein energy among all Borel probabilities. No second moment is needed
for a competitor: its objective is interpreted in `[0,∞]`.

Sources: Kim, Pass and Schneider, Definition 3.8 and §3A,
https://doi.org/10.2140/paa.2020.2.581; the single-atom case of the horizontal barycenter is
proved here by integration of the Euclidean variance identity. -/
theorem dirac_affineCombination_minimizes {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (w : ι → ℝ≥0) (x : ι → E) (hw : ∑ i, (w i : ℝ) = 1) (η : ProbabilityMeasure E) :
    let b := Finset.univ.affineCombination ℝ x (fun i ↦ (w i : ℝ))
    ∑ i, (w i : ℝ≥0∞) * transportCost 2 ⟨Measure.dirac b, inferInstance⟩
        ⟨Measure.dirac (x i), inferInstance⟩ ≤
      ∑ i, (w i : ℝ≥0∞) * transportCost 2 η ⟨Measure.dirac (x i), inferInstance⟩ := by
  let b := Finset.univ.affineCombination ℝ x (fun i ↦ (w i : ℝ))
  let F : E → ℝ := fun y ↦ ∑ i, (w i : ℝ) * dist (x i) y ^ 2
  have hmin (y : E) : F b ≤ F y := by
    have hb := EuclideanGeometry.dist_affineCombination_const_sq x b hw
    have hy := EuclideanGeometry.dist_affineCombination_const_sq x y hw
    change dist b b ^ 2 = F b - _ at hb
    change dist b y ^ 2 = F y - _ at hy
    rw [dist_self, zero_pow (by decide : 2 ≠ 0)] at hb
    linarith [sq_nonneg (dist b y)]
  have eval (ρ : ProbabilityMeasure E) : (∑ i, (w i : ℝ≥0∞) * transportCost 2 ρ
      ⟨Measure.dirac (x i), inferInstance⟩) = ∫⁻ y, ENNReal.ofReal (F y) ∂(ρ : Measure E) := by
    have hsum (y : E) : ENNReal.ofReal (F y) =
        ∑ i, (w i : ℝ≥0∞) * ENNReal.ofReal (dist (x i) y ^ 2) := by
      dsimp only [F]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
      simp only [ENNReal.ofReal_mul (w _).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    simp_rw [hsum, transportCost_two_dirac_right]
    rw [lintegral_finsetSum Finset.univ (f := fun i y ↦ (w i : ℝ≥0∞) *
      ENNReal.ofReal (dist (x i) y ^ 2)) (fun i _ ↦ by fun_prop)]
    exact Finset.sum_congr rfl fun i _ ↦ (lintegral_const_mul' _ _ ENNReal.coe_ne_top).symm
  let δb : ProbabilityMeasure E := ⟨Measure.dirac b, inferInstance⟩
  apply (eval δb).le.trans
  apply LE.le.trans _ (eval η).symm.le
  change (∫⁻ y, ENNReal.ofReal (F y) ∂Measure.dirac b) ≤ _
  rw [lintegral_dirac]
  calc
    _ = ∫⁻ _ : E, ENNReal.ofReal (F b) ∂(η : Measure E) := by simp
    _ ≤ _ := lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hmin y)

end QuadraticTransport
