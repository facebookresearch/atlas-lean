/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength
import Mathlib.Tactic.NormNum

/-!
# Tests for the IBD segment length distribution in a constant-size population

The two kernels at concrete times, a model that satisfies the hypotheses of the main statement
(non-vacuity), for both the Erlang-2 and the two-sided form, the Kingman pair run in generations,
the interval and tail probabilities and the conditional means at `N_e = 50` and `u = 1`, the
segment law's normalization, length-biasing and uniqueness, and the estimator at the matching
observed fraction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.IBDSegmentLength

open Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength

/-! ### The kernels -/

/-- At `t = 50` generations the distance to the first recombination is exponential of rate
`1` per cM. -/
example : recombinationDistanceKernel 50 = expMeasure 1 := by
  rw [recombinationDistanceKernel_apply_of_pos (by norm_num)]
  norm_num

/-- At `t = 0` the recombination distance kernel is the Dirac mass at `0` (a convention). -/
example : recombinationDistanceKernel 0 = Measure.dirac 0 :=
  recombinationDistanceKernel_apply_of_nonpos le_rfl

/-- At `t = 100` generations the spanning segment length is Erlang-2 of rate `2` per cM. -/
example : spanningLengthKernel 100 = gammaMeasure 2 2 := by
  rw [spanningLengthKernel_apply_of_pos (by norm_num)]
  norm_num

/-- At `t = -1` the Erlang-2 kernel is the Dirac mass at `0` (a convention). -/
example : spanningLengthKernel (-1) = Measure.dirac 0 :=
  spanningLengthKernel_apply_of_nonpos (by norm_num)

/-- At `t = 50`, two independent exponential distances of rate `1` add up to an Erlang-2 length
of rate `1`. -/
example : ((recombinationDistanceKernel ×ₖ recombinationDistanceKernel).map
    (fun p : ℝ × ℝ => p.1 + p.2)) 50 = gammaMeasure 2 1 := by
  rw [map_add_prod_recombinationDistanceKernel, spanningLengthKernel_apply_of_pos (by norm_num)]
  norm_num

/-! ### Non-vacuity: a model satisfying the hypotheses -/

/-- The model as a joint law: on `ℝ × ℝ` with the law `Exp(1/50) ⊗ₘ spanningLengthKernel`, the first
coordinate is the time `t` and the second the spanning length `L`. -/
theorem hasLaw_fst_compProd :
    HasLaw Prod.fst (expMeasure (50 : ℝ)⁻¹)
      (expMeasure (50 : ℝ)⁻¹ ⊗ₘ spanningLengthKernel) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 50⁻¹ by norm_num)
  exact ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, Measure.fst_compProd]⟩

theorem hasCondDistrib_snd_compProd :
    HasCondDistrib Prod.snd Prod.fst spanningLengthKernel
      (expMeasure (50 : ℝ)⁻¹ ⊗ₘ spanningLengthKernel) := by
  rw [HasCondDistrib, hasLaw_fst_compProd.map_eq]
  exact HasLaw.id

/-- The main statement applies to this model: the second coordinate has the spanning length law,
of density `100 * 50 ^ 2 * l / (50 + l * 50) ^ 3 = 2 * l / (1 + l) ^ 3` on `l ≥ 0`, under which a
site is spanned by a shared segment of length in `[0, 1]` with probability `1 / 4`. -/
example : HasLaw Prod.snd (spanningLengthLaw 50) (expMeasure (50 : ℝ)⁻¹ ⊗ₘ spanningLengthKernel) ∧
    (spanningLengthLaw 50).real (Icc 0 1) = 1 / 4 := by
  obtain ⟨-, ⟨hL, -, -, hIcc, -⟩, -⟩ :=
    ibdSegmentLength_constantSize.{0, 0} (show (0 : ℝ) < 50 by norm_num)
  refine ⟨hL _ Prod.fst Prod.snd hasLaw_fst_compProd hasCondDistrib_snd_compProd, ?_⟩
  rw [(hIcc 0 1 le_rfl zero_le_one).1, (hIcc 0 1 le_rfl zero_le_one).2]
  norm_num

/-- The two-sided form of the model: on `ℝ × (ℝ × ℝ)` with the law
`Exp(1/50) ⊗ₘ (recombinationDistanceKernel ×ₖ recombinationDistanceKernel)`, the distances to the
first recombination on either side add up to a spanning length with the Erlang-2 kernel. -/
example : HasCondDistrib (fun ω : ℝ × (ℝ × ℝ) => ω.2.1 + ω.2.2) Prod.fst spanningLengthKernel
    (expMeasure (50 : ℝ)⁻¹ ⊗ₘ (recombinationDistanceKernel ×ₖ recombinationDistanceKernel)) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 50⁻¹ by norm_num)
  have ht : HasLaw Prod.fst (expMeasure (50 : ℝ)⁻¹)
      (expMeasure (50 : ℝ)⁻¹ ⊗ₘ (recombinationDistanceKernel ×ₖ recombinationDistanceKernel)) :=
    ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, Measure.fst_compProd]⟩
  have hD : HasCondDistrib (fun ω : ℝ × (ℝ × ℝ) => (ω.2.1, ω.2.2)) Prod.fst
      (recombinationDistanceKernel ×ₖ recombinationDistanceKernel)
      (expMeasure (50 : ℝ)⁻¹ ⊗ₘ (recombinationDistanceKernel ×ₖ recombinationDistanceKernel)) := by
    rw [HasCondDistrib, ht.map_eq]
    exact HasLaw.id
  exact (ibdSegmentLength_constantSize.{0, 0} (show (0 : ℝ) < 50 by norm_num)).1 _ _ _ _ ht hD

/-- The expected fraction of the genome: with one site under the model, the expected fraction of
sites spanned by a shared segment longer than `1` cM is `3 / 4` at `N_e = 50`. -/
example : ∫ ω, ((Finset.univ : Finset (Fin 1)).card : ℝ)⁻¹ *
      ∑ γ ∈ (Finset.univ : Finset (Fin 1)), (Ici 1).indicator 1 ((fun _ => Prod.snd) γ ω)
        ∂(expMeasure (50 : ℝ)⁻¹ ⊗ₘ spanningLengthKernel) = 3 / 4 := by
  rw [((ibdSegmentLength_constantSize.{0, 0} (show (0 : ℝ) < 50 by norm_num)).2.2.1 _ _
    (fun _ => Prod.fst) (fun _ => Prod.snd) Finset.univ_nonempty
    (fun _ _ => ⟨hasLaw_fst_compProd, hasCondDistrib_snd_compProd⟩)).2 1 zero_le_one]
  norm_num

/-- The Kingman pair: on `ℝ × ℝ` with the law `Exp(1) ⊗ₘ (spanningLengthKernel at 50 x)`, the
first coordinate is the holding time `T₂ ~ Exp(1)` of a Kingman coalescent of a pair, and, run in
generations at size `50`, the time to the common ancestor is `50 * T₂`. The second coordinate,
whose conditional law given `50 * T₂` is the Erlang-2 kernel, then has the spanning length law. -/
example : HasLaw Prod.snd (spanningLengthLaw 50)
    (expMeasure 1 ⊗ₘ spanningLengthKernel.comap (fun x : ℝ => 50 * x) (by fun_prop)) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have hfst : HasLaw Prod.fst (expMeasure 1)
      (expMeasure 1 ⊗ₘ spanningLengthKernel.comap (fun x : ℝ => 50 * x) (by fun_prop)) :=
    ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, Measure.fst_compProd]⟩
  have : IsProbabilityMeasure
      (expMeasure 1 ⊗ₘ spanningLengthKernel.comap (fun x : ℝ => 50 * x) (by fun_prop)) :=
    hfst.isProbabilityMeasure
  have : Subsingleton (Finset.Icc 2 2) :=
    ⟨fun a b => Subtype.ext (by have := Finset.mem_Icc.1 a.2; have := Finset.mem_Icc.1 b.2; omega)⟩
  let K : MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanTimes
      (expMeasure 1 ⊗ₘ spanningLengthKernel.comap (fun x : ℝ => 50 * x) (by fun_prop)) 2 :=
    { T := fun _ => Prod.fst
      hasLaw := fun k hk => by
        obtain rfl : k = 2 := by have := Finset.mem_Icc.1 hk; omega
        simpa using hfst
      indep := iIndepFun.of_subsingleton }
  have hD : HasCondDistrib Prod.snd Prod.fst
      (spanningLengthKernel.comap (fun x : ℝ => 50 * x) (by fun_prop))
      (expMeasure 1 ⊗ₘ spanningLengthKernel.comap (fun x : ℝ => 50 * x) (by fun_prop)) := by
    rw [HasCondDistrib, hfst.map_eq]
    exact HasLaw.id
  exact hasLaw_spanningLengthLaw_of_kingmanTimes K (by norm_num) hD.comp_right

/-! ### Values at `N_e = 50` -/

/-- A site is spanned by a shared segment longer than `1` cM with probability `3 / 4`. -/
example : (spanningLengthLaw 50).real (Ici 1) = 3 / 4 := by
  rw [spanningLengthLaw_real_Ici (by norm_num) zero_le_one,
    integral_Ioi_spanningDensity (by norm_num) zero_le_one]
  norm_num

/-- At `u = 0` the tail probability is `1`: the spanning length law is a probability law. -/
example : (spanningLengthLaw 50).real (Ici 0) = 1 := by
  rw [spanningLengthLaw_real_Ici (by norm_num) le_rfl,
    integral_Ioi_spanningDensity (by norm_num) le_rfl]
  norm_num

/-- A shared segment has length in `[0, 1]` with probability `3 / 4`. -/
example : (segmentLengthLaw 50).real (Icc 0 1) = 3 / 4 := by
  rw [segmentLengthLaw_real_Icc (by norm_num) le_rfl zero_le_one]
  norm_num

/-- The segment length law has mean `50 / 50 = 1` cM. -/
example : ∫ l, l ∂segmentLengthLaw 50 = 1 := by
  rw [integral_id_segmentLengthLaw (by norm_num)]
  norm_num

/-- The mean length of a segment of length in `[0, 1]` is `50 / 150 = 1 / 3`. -/
example : ∫ l, l ∂(segmentLengthLaw 50)[|Icc 0 1] = 1 / 3 := by
  rw [integral_cond_segmentLengthLaw_Icc (by norm_num) le_rfl zero_lt_one]
  norm_num

/-- The mean length of a segment longer than `1` cM is `50 / 50 + 2 = 3`. -/
example : ∫ l, l ∂(segmentLengthLaw 50)[|Ici 1] = 3 := by
  rw [integral_cond_segmentLengthLaw_Ici (by norm_num) zero_le_one]
  norm_num

/-! ### The segment length law -/

/-- The segment length law is a probability law with no mass on `l ≤ 0`, so it satisfies the
hypotheses of the uniqueness clause. -/
example : IsProbabilityMeasure (segmentLengthLaw 50) ∧ segmentLengthLaw 50 (Iic 0) = 0 :=
  ⟨isProbabilityMeasure_segmentLengthLaw (by norm_num), segmentLengthLaw_Iic_zero (by norm_num)⟩

/-- At `u = 0` the segment tail probability is `1`. -/
example : (segmentLengthLaw 50).real (Ici 0) = 1 := by
  rw [segmentLengthLaw_real_Ici (by norm_num) le_rfl]
  norm_num

/-- At `N_e = 50` the mean segment length is `1`, so the length-biased version of the segment law
has density `l` with respect to it, and it is the spanning length law. -/
example : (segmentLengthLaw 50).withDensity (fun l => ENNReal.ofReal l) = spanningLengthLaw 50 := by
  have h := withDensity_segmentLengthLaw (show (0 : ℝ) < 50 by norm_num)
  rw [integral_id_segmentLengthLaw (by norm_num)] at h
  norm_num at h
  exact h

/-- Uniqueness: any probability law `ν` of positive lengths whose length-biased version is the
spanning law at `N_e = 50` gives `[0, 1]` the probability `3 / 4` of the segment law. -/
example (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Iic 0) = 0)
    (h : ν.withDensity (fun l => ENNReal.ofReal (l / ∫ x, x ∂ν)) = spanningLengthLaw 50) :
    ν.real (Icc 0 1) = 3 / 4 := by
  rw [eq_segmentLengthLaw_of_withDensity_eq (by norm_num) hν h,
    segmentLengthLaw_real_Icc (by norm_num) le_rfl zero_le_one]
  norm_num

/-! ### The estimator -/

/-- The observed fraction `3 / 4` of the genome in segments longer than `1` cM gives the estimate
`N̂_e = 50 * (1 / 4 + 1 / 2) / (3 / 4) = 50`. -/
example : populationSizeEstimate 1 (3 / 4) = 50 := by
  have h : √(1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [populationSizeEstimate, h]
  norm_num

/-- The estimate inverts the tail probability: at `N_e = 50` and `u = 1` the tail is `3 / 4`, and
`50` is the only positive size that gives it. -/
example (N : ℝ) (hN : 0 < N) :
    100 * (25 + N * 1) / (50 + N * 1) ^ 2 = 3 / 4 ↔ N = 50 := by
  rw [spanningTail_eq_iff hN one_pos]
  have h : √(1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [populationSizeEstimate, h]
  norm_num

/-- Junk values: at `p̂ = 0` Lean's `x / 0 = 0` makes the estimate `0`, and at `p̂ = 2` the
convention `√x = 0` for `x < 0` makes it negative. Neither is a positive size, as the tail
probability always lies in `(0, 1)` for `u > 0`. -/
example : populationSizeEstimate 1 0 = 0 ∧ populationSizeEstimate 1 2 = -25 := by
  refine ⟨by simp [populationSizeEstimate], ?_⟩
  rw [populationSizeEstimate, Real.sqrt_eq_zero'.2 (by norm_num)]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.IBDSegmentLength
