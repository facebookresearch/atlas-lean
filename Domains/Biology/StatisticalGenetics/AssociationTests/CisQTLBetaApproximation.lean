/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MultipleTesting.MonteCarloPermutationPValue
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.CDF

/-!
# Beta approximation of cis-QTL permutation p-values

`WantedExt.Biology.CisQTLBetaApproximationWanted.minimumPValue` and
`WantedExt.Biology.CisQTLBetaApproximationWanted.scanMinimum` describe the nominal scan.
`WantedExt.Biology.CisQTLBetaApproximationWanted.extremeCount`,
`WantedExt.Biology.CisQTLBetaApproximationWanted.adaptiveStop`, and
`WantedExt.Biology.CisQTLBetaApproximationWanted.adaptivePValue` describe permutation sampling.
`WantedExt.Biology.CisQTLBetaApproximationWanted.betaLogLikelihood` and
`WantedExt.Biology.CisQTLBetaApproximationWanted.betaAdjustedPValue` describe the beta adjustment.
The strict-count section gives direct and adaptive procedures that do not count ties.

## Main results

* `WantedExt.Biology.CisQTLBetaApproximationWanted.cisQTL_permutation_beta_adjustment`:
  bounds for bounded nominal tests, direct and adaptive permutation adjustments, the minimum
  law of independent uniforms, likelihood identities for positive shapes and interior
  observations with a supplied maximizer, small adjusted values, and the beta probability
  integral transform.
* `WantedExt.Biology.CisQTLBetaApproximationWanted.strictPermutationPValue_spec`: the direct floor
  and the least-prefix adaptive stopping rule when only strictly smaller minima count.

## References

H. Ongen, A. Buil, A. A. Brown et al., "Fast and efficient QTL mapper for thousands
of molecular phenotypes", Bioinformatics 32(10) (2016), 1479–1485 (published online 26 December
2015), Sections 2.2–2.6 (Equations 1–5) and 3, https://doi.org/10.1093/bioinformatics/btv722.
-/

@[expose] public section

namespace WantedExt.Biology.CisQTLBetaApproximationWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting

/-- Minimum of a nonempty family of nominal p-values. -/
noncomputable def minimumPValue {L : ℕ} (hL : 0 < L) (p : Fin L → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ p

/-- The smallest, over the `L` variants, of the nominal p-value of the phenotype with its samples
permuted by `σ` against variant `i`'s unpermuted dosages, for a supplied nominal test; the identity
permutation gives the observed minimum. Ongen et al. (2016, Section 2.2) use the Pearson-correlation
test. -/
noncomputable def scanMinimum {N L : ℕ} (hL : 0 < L)
    (nominal : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (G : Fin L → Fin N → ℝ) (P : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  minimumPValue hL (fun i => nominal (P ∘ σ) (G i))

/-- Count permutation minima at most the observed minimum in the first `R` draws. -/
noncomputable def extremeCount (p : ℕ → ℝ) (pn : ℝ) (R : ℕ) : ℕ :=
  numBelow (fun j : Fin R => p j) pn

/-- First prefix attaining `B` extreme minima, or the budget `M`, including zero budgets. -/
noncomputable def adaptiveStop (p : ℕ → ℝ) (pn : ℝ) (B M : ℕ) : ℕ :=
  Nat.find (show ∃ t, B ≤ extremeCount p pn t ∨ t = M from ⟨M, Or.inr rfl⟩)

/-- The adaptive adjustment `(min(r_t, B) + 1) / (min(t, M) + 1)` on the prefix actually sampled,
where `t` is the adaptive stop and `r_t` is the number of the first `t` permutation minima that are
at most the observed minimum. -/
noncomputable def adaptivePValue (p : ℕ → ℝ) (pn : ℝ) (B M : ℕ) : ℝ :=
  let t := adaptiveStop p pn B M
  ((min (extremeCount p pn t) B : ℕ) + 1 : ℝ) / ((min t M : ℕ) + 1 : ℝ)

/-- Beta log-likelihood of the permutation minima; its statistical domain has positive
shape parameters and all observations strictly between zero and one. -/
noncomputable def betaLogLikelihood {R : ℕ} (p : Fin R → ℝ) (θ : ℝ × ℝ) : ℝ :=
  (θ.1 - 1) * ∑ j, Real.log (p j) +
    (θ.2 - 1) * ∑ j, Real.log (1 - p j) - (R : ℝ) * Real.log (beta θ.1 θ.2)

/-- Lower-tail adjusted value at the observed minimum, for the supplied beta shapes. -/
noncomputable def betaAdjustedPValue (θ : ℝ × ℝ) (pn : ℝ) : ℝ :=
  (betaMeasure θ.1 θ.2).real (Set.Iic pn)

private theorem minimum_bounds {L : ℕ} (hL : 0 < L) (p : Fin L → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : minimumPValue hL p ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.le_inf' _ _ (fun i _ => (hp i).1)
  · exact (Finset.inf'_le _ (Finset.mem_univ (⟨0, hL⟩ : Fin L))).trans (hp ⟨0, hL⟩).2

private theorem extremeCount_succ (p : ℕ → ℝ) (pn : ℝ) (n : ℕ) :
    extremeCount p pn (n + 1) = extremeCount p pn n + if p n ≤ pn then 1 else 0 := by
  classical
  simp only [extremeCount, numBelow, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

-- A count that starts at zero and grows by at most one cannot overshoot its stopping target.
private theorem adaptiveStop_properties_of_count (c : ℕ → ℕ) (hc0 : c 0 = 0)
    (hcstep : ∀ n, c (n + 1) ≤ c n + 1) (B M : ℕ) :
    let t := Nat.find (show ∃ t, B ≤ c t ∨ t = M from ⟨M, Or.inr rfl⟩)
    t ≤ M ∧ c t ≤ B ∧ (t = M ∨ c t = B) ∧ (∀ s < t, s < M ∧ c s < B) := by
  let hex : ∃ t, B ≤ c t ∨ t = M := ⟨M, Or.inr rfl⟩
  let t := Nat.find hex
  change t ≤ M ∧ c t ≤ B ∧ (t = M ∨ c t = B) ∧ (∀ s < t, s < M ∧ c s < B)
  have htM : t ≤ M := Nat.find_min' hex (Or.inr rfl)
  have hprev (s : ℕ) (hs : s < t) : s < M ∧ c s < B := by
    have h := Nat.find_min hex hs
    exact ⟨hs.trans_le htM, Nat.lt_of_not_ge fun hc => h (Or.inl hc)⟩
  have hcount : c t ≤ B := by
    cases ht : t with
    | zero => simp [hc0]
    | succ n =>
      have hn : n < t := by omega
      exact (hcstep n).trans (Nat.succ_le_of_lt (hprev n hn).2)
  refine ⟨htM, hcount, ?_, hprev⟩
  rcases Nat.find_spec hex with hc | ht
  · exact Or.inr (Nat.le_antisymm hcount hc)
  · exact Or.inl ht

private theorem adaptive_properties (p : ℕ → ℝ) (pn : ℝ) (B M : ℕ) :
    let t := adaptiveStop p pn B M
    t ≤ M ∧ extremeCount p pn t ≤ B ∧
      (t = M ∨ extremeCount p pn t = B) ∧
      (∀ s < t, s < M ∧ extremeCount p pn s < B) ∧
      adaptivePValue p pn B M =
        ((extremeCount p pn t : ℝ) + 1) / ((t : ℝ) + 1) := by
  have hc0 : extremeCount p pn 0 = 0 := by simp [extremeCount, numBelow]
  have hcstep (n : ℕ) : extremeCount p pn (n + 1) ≤ extremeCount p pn n + 1 := by
    rw [extremeCount_succ]
    split_ifs <;> omega
  obtain ⟨htM, hcount, hstop, hprev⟩ :=
    adaptiveStop_properties_of_count (extremeCount p pn) hc0 hcstep B M
  change adaptiveStop p pn B M ≤ M at htM
  change extremeCount p pn (adaptiveStop p pn B M) ≤ B at hcount
  refine ⟨htM, hcount, hstop, hprev, ?_⟩
  simp only [adaptivePValue, min_eq_left hcount, min_eq_left htM]

private theorem beta_likelihood {R : ℕ} (p : Fin R → ℝ) (θ : ℝ × ℝ)
    (hα : 0 < θ.1) (hβ : 0 < θ.2) (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1) :
    betaLogLikelihood p θ = ∑ j, Real.log (betaPDFReal θ.1 θ.2 (p j)) := by
  have hd (j : Fin R) : Real.log (betaPDFReal θ.1 θ.2 (p j)) =
      (θ.1 - 1) * Real.log (p j) + (θ.2 - 1) * Real.log (1 - p j) -
        Real.log (beta θ.1 θ.2) := by
    have hb := beta_pos hα hβ
    have hx := (hp j).1
    have hy : 0 < 1 - p j := sub_pos.mpr (hp j).2
    rw [betaPDFReal, ite_eq_left (show 0 < p j ∧ p j < 1 from hp j), Real.log_mul
      (mul_ne_zero (one_div_ne_zero hb.ne') (Real.rpow_pos_of_pos hx _).ne')
      (Real.rpow_pos_of_pos hy _).ne',
      Real.log_mul (one_div_ne_zero hb.ne') (Real.rpow_pos_of_pos hx _).ne',
      Real.log_div one_ne_zero hb.ne', Real.log_one,
      Real.log_rpow hx, Real.log_rpow hy]
    ring
  simp only [hd, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, betaLogLikelihood]

private theorem beta_adjusted_bounds (θ : ℝ × ℝ) (hα : 0 < θ.1) (hβ : 0 < θ.2)
    (q : ℝ) : betaAdjustedPValue θ q ∈ Set.Icc (0 : ℝ) 1 := by
  let := isProbabilityMeasureBeta hα hβ
  rw [betaAdjustedPValue, ← cdf_eq_real]
  exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩


private theorem beta_zero (α β : ℝ) : (betaMeasure α β) (Set.Iic 0) = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic (fun x hx => betaPDF_eq_zero_of_nonpos hx)

private theorem beta_cdf_continuous (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Continuous (cdf (betaMeasure α β)) := by
  let := isProbabilityMeasureBeta hα hβ
  let : NullSingletonClass (betaMeasure α β) := by unfold betaMeasure; infer_instance
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf _).rightLim_eq]
  have h : ENNReal.ofReal (cdf (betaMeasure α β) x -
      Function.leftLim (cdf (betaMeasure α β)) x) = 0 := by
    rw [← StieltjesFunction.measure_singleton, measure_cdf, measure_singleton]
  have hle := (monotone_cdf (betaMeasure α β)).leftLim_le (x := x) le_rfl
  exact le_antisymm hle (by linarith [ENNReal.ofReal_eq_zero.mp h])

private theorem beta_small (θ : ℝ × ℝ) (hα : 0 < θ.1) (hβ : 0 < θ.2)
    (R : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      betaAdjustedPValue θ q < ε / ((R : ℝ) + 1) := by
  let := isProbabilityMeasureBeta hα hβ
  have hz : cdf (betaMeasure θ.1 θ.2) 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, beta_zero, ENNReal.toReal_zero]
  have he : 0 < ε / ((R : ℝ) + 1) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp
    ((cdf (betaMeasure θ.1 θ.2)).right_continuous 0) _ he
  let q := min δ 1 / 2
  have hq : 0 < q := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have hqd : q < δ := by dsimp [q]; linarith [min_le_left δ 1]
  have hq1 : q < 1 := by dsimp [q]; linarith [min_le_right δ 1]
  refine ⟨q, ⟨hq, hq1⟩, ?_⟩
  rw [betaAdjustedPValue, ← cdf_eq_real]
  have h := hd (show q ∈ Set.Ici 0 from hq.le) (by simpa [Real.dist_eq, abs_of_pos hq] using hqd)
  simpa [Real.dist_eq, hz, abs_of_nonneg (cdf_nonneg _ _)] using h


private theorem beta_upper_zero (α β : ℝ) : (betaMeasure α β) (Set.Ioi 1) = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioi]
  exact setLIntegral_eq_zero measurableSet_Ioi (fun x hx => betaPDF_eq_zero_of_one_le hx.le)

private theorem beta_cdf_one (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    cdf (betaMeasure α β) 1 = 1 := by
  let := isProbabilityMeasureBeta hα hβ
  have h := measureReal_compl (μ := betaMeasure α β) (s := Set.Ioi 1) measurableSet_Ioi
  rw [cdf_eq_real]
  simpa [Set.compl_Ioi, measureReal_def, beta_upper_zero] using h

private theorem beta_cdf_strict (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (cdf (betaMeasure α β)) (Set.Icc (0 : ℝ) 1) := by
  let := isProbabilityMeasureBeta hα hβ
  intro x hx y hy hxy
  have hpos : 0 < (betaMeasure α β) (Set.Ioc x y) := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Ioc]
    apply (setLIntegral_pos_iff ((measurable_betaPDFReal α β).ennreal_ofReal)).mpr
    apply lt_of_lt_of_le (show 0 < volume (Set.Ioo x y) by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))
    apply measure_mono
    intro z hz
    refine ⟨?_, ⟨hz.1, hz.2.le⟩⟩
    exact (ENNReal.ofReal_pos.mpr (betaPDFReal_pos (hx.1.trans_lt hz.1)
      (hz.2.trans_le hy.2) hα hβ)).ne'
  have hreal : 0 < (betaMeasure α β).real (Set.Ioc x y) :=
    ENNReal.toReal_pos hpos.ne' (by finiteness)
  have hunion : Set.Iic x ∪ Set.Ioc x y = Set.Iic y := by
    ext z
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro (h | h)
      · exact h.trans hxy.le
      · exact h.2
    · intro hz
      by_cases hzx : z ≤ x
      · exact Or.inl hzx
      · exact Or.inr ⟨lt_of_not_ge hzx, hz⟩
  have hd : Disjoint (Set.Iic x) (Set.Ioc x y) :=
    Set.disjoint_left.mpr (fun z hz hxz => (not_lt_of_ge hz) hxz.1)
  have h := measureReal_union (μ := betaMeasure α β) hd measurableSet_Ioc
  rw [hunion, ← cdf_eq_real, ← cdf_eq_real] at h
  linarith

private theorem beta_support (α β : ℝ) :
    ∀ᵐ x ∂betaMeasure α β, x ∈ Set.Icc (0 : ℝ) 1 := by
  apply ae_iff.mpr
  apply measure_mono_null (t := Set.Iic 0 ∪ Set.Ioi 1)
  · intro x hx
    by_cases hx0 : x ≤ 0
    · exact Or.inl hx0
    · exact Or.inr (by
        have : ¬ (0 ≤ x ∧ x ≤ 1) := hx
        exact lt_of_not_ge (fun hx1 => this ⟨(lt_of_not_ge hx0).le, hx1⟩))
  · exact measure_union_null (beta_zero α β) (beta_upper_zero α β)

private theorem beta_transform (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    HasLaw (cdf (betaMeasure α β)) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (betaMeasure α β) := by
  let := isProbabilityMeasureBeta hα hβ
  have hcont := beta_cdf_continuous α β hα hβ
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  apply Measure.ext_of_Iic
  intro z
  rw [Measure.map_apply_of_aemeasurable hcont.measurable.aemeasurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hz0 : z < 0
  · have hp : (cdf (betaMeasure α β)) ⁻¹' Set.Iic z = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (hz0.trans_le (cdf_nonneg _ x))
    have hi : Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      exact fun hx => (not_le_of_gt hz0) (hx.2.1.trans hx.1)
    rw [hp, hi, measure_empty, measure_empty]
  · by_cases hz1 : 1 < z
    · have hp : (cdf (betaMeasure α β)) ⁻¹' Set.Iic z = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (cdf_le_one _ x).trans hz1.le
      have hi : Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
        exact Set.inter_eq_right.mpr (fun x hx => hx.2.trans hz1.le)
      simp [hp, hi]
    · have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt hz0, le_of_not_gt hz1⟩
      have hf0 : cdf (betaMeasure α β) 0 = 0 := by
        rw [cdf_eq_real, measureReal_def, beta_zero, ENNReal.toReal_zero]
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
        hcont.continuousOn (show z ∈ Set.Icc (cdf (betaMeasure α β) 0)
          (cdf (betaMeasure α β) 1) by rwa [hf0, beta_cdf_one α β hα hβ])
      have he : (cdf (betaMeasure α β)) ⁻¹' Set.Iic z =ᵐ[betaMeasure α β] Set.Iic x := by
        filter_upwards [beta_support α β] with y hy
        simp only [Set.mem_preimage, Set.mem_Iic]
        constructor
        · intro h
          by_contra hle
          have hs := beta_cdf_strict α β hα hβ hx hy (lt_of_not_ge hle)
          rw [hfx] at hs
          exact (not_lt_of_ge h) hs
        · intro h
          rw [← hfx]
          exact monotone_cdf _ h
      rw [measure_congr he, ← ofReal_cdf, hfx]
      have hi : Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 z := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hz.2⟩⟩
      simp [hi]


private theorem beta_one_shape (n : ℕ) : beta 1 (n + 1 : ℝ) = 1 / (n + 1 : ℝ) := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hg : Real.Gamma (n + 1 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [beta, Real.Gamma_one, one_mul, add_comm (1 : ℝ), Real.Gamma_add_one hn]
  field_simp

private theorem beta_min_cdf {L : ℕ} (hL : 0 < L) (q : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (betaMeasure 1 (L : ℝ)).real (Set.Iic q) = 1 - (1 - q) ^ L := by
  cases L with
  | zero => omega
  | succ n =>
    have hpdf (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
        betaPDFReal 1 (n + 1 : ℝ) x = (n + 1 : ℝ) * (1 - x) ^ n := by
      rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), beta_one_shape]
      simp
    have hnonneg (x : ℝ) : 0 ≤ betaPDFReal 1 (n + 1 : ℝ) x := by
      by_cases hx : 0 < x ∧ x < 1
      · exact (betaPDFReal_pos hx.1 hx.2 zero_lt_one (by positivity)).le
      · simp [betaPDFReal, hx]
    have hdiff : (betaMeasure 1 (n + 1 : ℝ)) (Set.Ioc 0 q) =
        (betaMeasure 1 (n + 1 : ℝ)) (Set.Iic q) := by
      rw [← Set.Iic_sdiff_Iic]
      exact measure_sdiff_null (beta_zero _ _)
    simp only [Nat.cast_add, Nat.cast_one]
    change (betaMeasure 1 (n + 1 : ℝ)).real (Set.Iic q) = _
    rw [measureReal_def, ← hdiff]
    change (volume.withDensity (betaPDF 1 (n + 1 : ℝ))).real (Set.Ioc 0 q) = _
    change (volume.withDensity (fun x => ENNReal.ofReal
      (betaPDFReal 1 (n + 1 : ℝ) x))).real (Set.Ioc 0 q) = _
    rw [withDensity_real_apply_eq_integral
      ((measurable_betaPDFReal 1 (n + 1 : ℝ)).ennreal_ofReal.aemeasurable)
      (Filter.Eventually.of_forall (fun x _ => ENNReal.ofReal_lt_top))
      measurableSet_Ioc.nullMeasurableSet]
    simp only [ENNReal.toReal_ofReal (hnonneg _)]
    have he : ∫ x in Set.Ioc 0 q, betaPDFReal 1 (n + 1 : ℝ) x =
        ∫ x in Set.Ioc 0 q, (n + 1 : ℝ) * (1 - x) ^ n := by
      apply integral_congr_ae
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
        apply ae_iff.mpr
        simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hne] with x hx hx1
      exact hpdf x ⟨hx.1, lt_of_le_of_ne (hx.2.trans hq.2) hx1⟩
    rw [he, ← intervalIntegral.integral_of_le hq.1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) 1, integral_pow]
    simp only [sub_zero, one_pow]
    field_simp

private theorem minimum_aemeasurable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ} (hL : 0 < L) (X : Fin L → Ω → ℝ) (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun ω => minimumPValue hL (fun i => X i ω)) μ := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  simpa only [minimumPValue, Finset.inf'_univ_eq_ciInf] using AEMeasurable.iInf hX

private theorem minimum_uniform_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} (hL : 0 < L) (X : Fin L → Ω → ℝ)
    (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | minimumPValue hL (fun i => X i ω) ≤ q} = 1 - (1 - q) ^ L := by
  have hm := minimum_aemeasurable μ hL X (fun i => (hX i).aemeasurable)
  have he : {ω | q < minimumPValue hL (fun i => X i ω)} =
      ⋂ i ∈ (Finset.univ : Finset (Fin L)), X i ⁻¹' Set.Ioi q := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi,
      Finset.mem_univ, forall_const, minimumPValue]
    simpa only [Finset.mem_univ, forall_const] using
      (Finset.lt_inf'_iff (s := Finset.univ)
        (f := fun i => X i ω) (a := q) ⟨⟨0, hL⟩, Finset.mem_univ _⟩)
  have hxi (i : Fin L) : μ (X i ⁻¹' Set.Ioi q) = ENNReal.ofReal (1 - q) := by
    rw [← Measure.map_apply_of_aemeasurable (hX i).aemeasurable measurableSet_Ioi,
      (hX i).map_eq, Measure.restrict_apply measurableSet_Ioi]
    have heq : Set.Ioi q ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc q 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hq.1.trans h.1.le, h.2⟩⟩
    simp [heq]
  have hs : μ {ω | q < minimumPValue hL (fun i => X i ω)} =
      ENNReal.ofReal (1 - q) ^ L := by
    rw [he, hi.measure_inter_preimage_eq_mul Finset.univ (fun i _ => measurableSet_Ioi)]
    simp only [hxi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcomp := measureReal_compl₀ (μ := μ)
    (hm.nullMeasurable (s := Set.Ioi q) measurableSet_Ioi)
  have hc : {ω | q < minimumPValue hL (fun i => X i ω)}ᶜ =
      {ω | minimumPValue hL (fun i => X i ω) ≤ q} := by ext ω; simp
  change μ.real {ω | q < minimumPValue hL (fun i => X i ω)}ᶜ =
    μ.real Set.univ - μ.real {ω | q < minimumPValue hL (fun i => X i ω)} at hcomp
  rw [hc] at hcomp
  rw [hcomp, probReal_univ, measureReal_def, hs, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]


private theorem minimum_uniform_law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} (hL : 0 < L) (X : Fin L → Ω → ℝ)
    (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    HasLaw (fun ω => minimumPValue hL (fun i => X i ω)) (betaMeasure 1 (L : ℝ)) μ := by
  let := isProbabilityMeasureBeta zero_lt_one (show 0 < (L : ℝ) by exact_mod_cast hL)
  have hm := minimum_aemeasurable μ hL X (fun i => (hX i).aemeasurable)
  have hb : ∀ᵐ ω ∂μ, minimumPValue hL (fun i => X i ω) ∈ Set.Icc (0 : ℝ) 1 := by
    have hx (i : Fin L) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
      apply ((hX i).ae_iff measurableSet_Icc.mem).mpr
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [ae_all_iff.mpr hx] with ω hω
    exact minimum_bounds hL _ hω
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_Iic
  intro q
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change (μ.map (fun ω => minimumPValue hL (fun i => X i ω))).real (Set.Iic q) =
    (betaMeasure 1 (L : ℝ)).real (Set.Iic q)
  rw [map_measureReal_apply_of_aemeasurable hm measurableSet_Iic]
  by_cases hq0 : q < 0
  · have he : (fun ω => minimumPValue hL (fun i => X i ω)) ⁻¹' Set.Iic q =ᵐ[μ] ∅ := by
      filter_upwards [hb] with ω hω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (hq0.trans_le hω.1)
    rw [measureReal_congr he, measureReal_empty]
    exact (measureReal_mono_null (Set.Iic_subset_Iic.mpr hq0.le)
      (show (betaMeasure 1 (L : ℝ)).real (Set.Iic 0) = 0 by
        simp [measureReal_def, beta_zero])).symm
  · by_cases hq1 : 1 < q
    · have he : (fun ω => minimumPValue hL (fun i => X i ω)) ⁻¹' Set.Iic q =ᵐ[μ] Set.univ := by
        filter_upwards [hb] with ω hω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact hω.2.trans hq1.le
      rw [measureReal_congr he, probReal_univ]
      have he' : Set.Iic q =ᵐ[betaMeasure 1 (L : ℝ)] Set.univ := by
        filter_upwards [beta_support 1 (L : ℝ)] with x hx
        simp only [Set.mem_Iic, Set.mem_univ, iff_true]
        exact hx.2.trans hq1.le
      rw [measureReal_congr he', probReal_univ]
    · have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt hq0, le_of_not_gt hq1⟩
      exact (minimum_uniform_tail μ hL X hi hX q hq).trans (beta_min_cdf hL q hq).symm


/-- Cis-QTL permutation adjustment and the beta approximation of permutation minima. For a
nominal test with values in `[0, 1]`, the observed minimum `p_n` (identity permutation) and the
permutation minima `p_j` lie in `[0, 1]`. With `r` the number of the first `R` permutation minima
at most `p_n`, the direct permutation p-value of the negated minimum is `p_d = (r + 1)/(R + 1)`, so
`p_d ≥ 1/(R + 1)`. The adaptive stop `t` satisfies `t ≤ M`, at most `B` of the first `t` minima are
at most `p_n`, either `t = M` or exactly `B` are, and no earlier `s < t` reaches `M` or `B`; the
adaptive p-value is `(r_t + 1)/(t + 1)`, with `r_t` the number of the first `t` minima at most
`p_n`. Ties count as extreme; Ongen et al. (Sections 2.3–2.4) count only null correlations stronger
than the observed one. Permuting the phenotype alone preserves the fixed genotypes and their LD.

For `L` jointly independent `Uniform[0, 1]` p-values, the minimum has law `Beta(1, L)`, with
`Pr(min ≤ q) = 1 - (1 - q)^L` for `q ∈ [0, 1]`. Let `θ` be a supplied pair with positive shapes that
maximises the beta log-likelihood of the `R` permutation minima, all in `(0, 1)`. Then that
log-likelihood equals `∑ⱼ log f_θ(p_j)`, with `f_θ` the `Beta(θ₁, θ₂)` density and
`B(θ₁, θ₂) = Γ(θ₁) Γ(θ₂)/Γ(θ₁ + θ₂)`, and the beta-adjusted value `p_b = Pr(U ≤ p_n)` for
`U ~ Beta(θ₁, θ₂)` lies in `[0, 1]`. For positive shapes and every `ε > 0`, some observation in
`(0, 1)` has adjusted value below `ε/(R + 1)`, so `p_b` can fall far below the floor `1/(R + 1)`.
If `U` has law `Beta(θ₁, θ₂)`, then `p_b(U)` is uniform on `[0, 1]`. Existence of a maximiser is not
asserted.

Source: H. Ongen, A. Buil, A. A. Brown et al., "Fast and efficient QTL mapper for thousands
of molecular phenotypes", Bioinformatics 32(10) (2016), 1479–1485 (published online 26 December
2015), Sections 2.2–2.6 (Equations 1–5) and 3, https://doi.org/10.1093/bioinformatics/btv722. -/
public theorem cisQTL_permutation_beta_adjustment
    (N L R B M : ℕ) (hL : 0 < L)
    (nominal : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hnominal : ∀ P g, nominal P g ∈ Set.Icc (0 : ℝ) 1)
    (G : Fin L → Fin N → ℝ) (P : Fin N → ℝ)
    (g : ℕ → Equiv.Perm (Fin N)) :
    let pn := scanMinimum hL nominal G P 1
    let p := fun j => scanMinimum hL nominal G P (g j)
    let r := extremeCount p pn R
    let t := adaptiveStop p pn B M
    let pd := monteCarloPermutationPValue
      (fun σ => -scanMinimum hL nominal G P σ) (1 : Equiv.Perm (Fin N))
      (fun j : Fin R => g j)
    (pn ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ∧
    (pd = ((r : ℝ) + 1) / ((R : ℝ) + 1) ∧ 1 / ((R : ℝ) + 1) ≤ pd) ∧
    (t ≤ M ∧ extremeCount p pn t ≤ B ∧
      (t = M ∨ extremeCount p pn t = B) ∧
      (∀ s < t, s < M ∧ extremeCount p pn s < B) ∧
      adaptivePValue p pn B M =
        ((extremeCount p pn t : ℝ) + 1) / ((t : ℝ) + 1)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin L → Ω → ℝ),
      iIndepFun X μ →
      (∀ i, HasLaw (X i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) →
      HasLaw (fun ω => minimumPValue hL (fun i => X i ω)) (betaMeasure 1 (L : ℝ)) μ ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1,
        μ.real {ω | minimumPValue hL (fun i => X i ω) ≤ q} = 1 - (1 - q) ^ L) ∧
    (∀ θ : ℝ × ℝ, 0 < θ.1 → 0 < θ.2 →
      (∀ j : Fin R, p j ∈ Set.Ioo (0 : ℝ) 1) →
      IsMaxOn (betaLogLikelihood (fun j : Fin R => p j))
        {η : ℝ × ℝ | 0 < η.1 ∧ 0 < η.2} θ →
      betaLogLikelihood (fun j : Fin R => p j) θ =
        ∑ j : Fin R, Real.log (betaPDFReal θ.1 θ.2 (p j)) ∧
      beta θ.1 θ.2 = Real.Gamma θ.1 * Real.Gamma θ.2 / Real.Gamma (θ.1 + θ.2) ∧
      betaAdjustedPValue θ pn = (betaMeasure θ.1 θ.2).real {u | u ≤ pn} ∧
      betaAdjustedPValue θ pn ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ θ : ℝ × ℝ, 0 < θ.1 → 0 < θ.2 →
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ Set.Ioo (0 : ℝ) 1,
        betaAdjustedPValue θ q < ε / ((R : ℝ) + 1)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : Ω → ℝ) (θ : ℝ × ℝ),
      0 < θ.1 → 0 < θ.2 → HasLaw U (betaMeasure θ.1 θ.2) μ →
      HasLaw (fun ω => betaAdjustedPValue θ (U ω))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    := by
  dsimp only
  have hbounds (σ : Equiv.Perm (Fin N)) :
      scanMinimum hL nominal G P σ ∈ Set.Icc (0 : ℝ) 1 :=
    minimum_bounds hL _ (fun i => hnominal _ _)
  refine ⟨⟨hbounds 1, fun j => hbounds (g j)⟩, ?_,
    adaptive_properties _ _ B M, ?_, ?_, ?_, ?_⟩
  · have hpd : monteCarloPermutationPValue
        (fun σ => -scanMinimum hL nominal G P σ) (1 : Equiv.Perm (Fin N))
        (fun j : Fin R => g j) =
        ((extremeCount (fun j => scanMinimum hL nominal G P (g j))
          (scanMinimum hL nominal G P 1) R : ℝ) + 1) / ((R : ℝ) + 1) := by
      simp [monteCarloPermutationPValue, extremeCount, numBelow, add_comm]
    refine ⟨hpd, ?_⟩
    rw [hpd]
    exact div_le_div_of_nonneg_right (by
      have hc : (0 : ℝ) ≤ extremeCount (fun j => scanMinimum hL nominal G P (g j))
        (scanMinimum hL nominal G P 1) R := Nat.cast_nonneg _
      linarith) (by positivity)
  · intro Ω _ μ _ X hi hX
    exact ⟨minimum_uniform_law μ hL X hi hX, minimum_uniform_tail μ hL X hi hX⟩
  · intro θ hα hβ hp _
    exact ⟨beta_likelihood _ θ hα hβ hp, rfl, rfl, beta_adjusted_bounds θ hα hβ _⟩
  · intro θ hα hβ ε hε
    exact beta_small θ hα hβ R ε hε
  · intro Ω _ μ _ U θ hα hβ hU
    let := isProbabilityMeasureBeta hα hβ
    simpa only [betaAdjustedPValue, ← cdf_eq_real] using
      (beta_transform θ.1 θ.2 hα hβ).fun_comp hU

section StrictPermutation

/-- **Strict count of permutation minima.** Given permutation minima `p`, an observed minimum
`pn`, and a prefix length `R`, count only the first `R` minima with `p j < pn`. An exact tie
is not more extreme. This is a deterministic count; no sampling or no-ties hypothesis is needed.

Source: Ongen et al., *Bioinformatics* 32(10) (2016), 1479–1485, §2.3, Eq. (1),
as verified from the open-access edition (PMC4866519) in the
[independent maintainer review](https://github.com/facebookresearch/atlas-lean/pull/54569#pullrequestreview-6359012050). -/
noncomputable def strictExtremeCount (p : ℕ → ℝ) (pn : ℝ) (R : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin R => p j < pn).card

/-- **Direct permutation value with strict counts.** For `R` sampled minima, report
`(r + 1) / (R + 1)`, where `r` counts only minima strictly below `pn`. The `+1` is the
observed-draw correction, not an instruction to count ties. The rule is defined even at `R = 0`.

Source: Ongen et al., *Bioinformatics* 32(10) (2016), 1479–1485, §2.3, Eq. (1),
as verified from the open-access edition (PMC4866519) in the
[independent maintainer review](https://github.com/facebookresearch/atlas-lean/pull/54569#pullrequestreview-6359012050). -/
noncomputable def strictDirectPValue (p : ℕ → ℝ) (pn : ℝ) (R : ℕ) : ℝ :=
  ((strictExtremeCount p pn R : ℝ) + 1) / ((R : ℝ) + 1)

/-- **Adaptive stopping with strict counts.** Stop at the least prefix in which the number of
minima strictly below `pn` reaches the target `B` or whose length is the budget `M`.
A tie does not advance the count.
If either `B` or `M` is zero, the stop is at the empty prefix.

Source: Ongen et al., *Bioinformatics* 32(10) (2016), 1479–1485, §2.4, Eq. (2),
as verified from the open-access edition (PMC4866519) in the
[independent maintainer review](https://github.com/facebookresearch/atlas-lean/pull/54569#pullrequestreview-6359012050). -/
noncomputable def strictAdaptiveStop (p : ℕ → ℝ) (pn : ℝ) (B M : ℕ) : ℕ :=
  Nat.find (show ∃ t, B ≤ strictExtremeCount p pn t ∨ t = M from ⟨M, Or.inr rfl⟩)

/-- **Adaptive permutation value with strict counts.** If `t` is the strict adaptive stop, use
`(min(r_t, B) + 1) / (min(t, M) + 1)`, where `r_t` counts strictly smaller minima in the first
`t` draws. This statistic is defined without any assumption about ties or the sampling law.

Source: Ongen et al., *Bioinformatics* 32(10) (2016), 1479–1485, §2.4, Eq. (2),
as verified from the open-access edition (PMC4866519) in the
[independent maintainer review](https://github.com/facebookresearch/atlas-lean/pull/54569#pullrequestreview-6359012050). -/
noncomputable def strictAdaptivePValue (p : ℕ → ℝ) (pn : ℝ) (B M : ℕ) : ℝ :=
  let t := strictAdaptiveStop p pn B M
  ((min (strictExtremeCount p pn t) B : ℕ) + 1 : ℝ) / ((min t M : ℕ) + 1 : ℝ)

private theorem strictExtremeCount_succ (p : ℕ → ℝ) (pn : ℝ) (n : ℕ) :
    strictExtremeCount p pn (n + 1) = strictExtremeCount p pn n + if p n < pn then 1 else 0 := by
  classical
  simp only [strictExtremeCount, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

/-- **Direct floor and least-prefix rule for strict cis-QTL permutation counts.** Let `p` be any
sequence of permutation minima and `pn` an observed minimum, and for each `s` let `r_s` be the
number of the first `s` minima strictly below `pn`, so that a tie is not counted. For any draw
count `R`, the direct value `(r_R + 1) / (R + 1)` is at least `1 / (R + 1)`. For a target `B` and
a budget `M`, let `t` be the least `s` with `B ≤ r_s` or `s = M`. Then `t ≤ M` and `r_t ≤ B`,
either `t = M` or `r_t = B`, every `s < t` has `s < M` and `r_s < B`, and the adaptive value
`(min(r_t, B) + 1) / (min(t, M) + 1)` equals `(r_t + 1) / (t + 1)`. No null-validity or no-ties
claim is made.

Source: Ongen et al., *Bioinformatics* 32(10) (2016), 1479–1485, §2.3, Eq. (1) and its floor,
and §2.4, Eq. (2), as verified from the open-access edition (PMC4866519) in the
[independent maintainer review](https://github.com/facebookresearch/atlas-lean/pull/54569#pullrequestreview-6359012050).
The bounds `t ≤ M` and `r_t ≤ B`, the stop equality `t = M ∨ r_t = B`, minimality, and the
simplification of the `min` caps are derived here from the stopping rule. -/
public theorem strictPermutationPValue_spec (p : ℕ → ℝ) (pn : ℝ) (R B M : ℕ) :
    let t := strictAdaptiveStop p pn B M
    1 / ((R : ℝ) + 1) ≤ strictDirectPValue p pn R ∧
      t ≤ M ∧ strictExtremeCount p pn t ≤ B ∧
      (t = M ∨ strictExtremeCount p pn t = B) ∧
      (∀ s < t, s < M ∧ strictExtremeCount p pn s < B) ∧
      strictAdaptivePValue p pn B M =
        ((strictExtremeCount p pn t : ℝ) + 1) / ((t : ℝ) + 1) := by
  have hc0 : strictExtremeCount p pn 0 = 0 := by simp [strictExtremeCount]
  have hcstep (n : ℕ) : strictExtremeCount p pn (n + 1) ≤ strictExtremeCount p pn n + 1 := by
    rw [strictExtremeCount_succ]
    split_ifs <;> omega
  obtain ⟨htM, hcount, hstop, hprev⟩ :=
    adaptiveStop_properties_of_count (strictExtremeCount p pn) hc0 hcstep B M
  change strictAdaptiveStop p pn B M ≤ M at htM
  change strictExtremeCount p pn (strictAdaptiveStop p pn B M) ≤ B at hcount
  refine ⟨?_, htM, hcount, hstop, hprev, ?_⟩
  · unfold strictDirectPValue
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · simp only [strictAdaptivePValue, min_eq_left hcount, min_eq_left htM]

end StrictPermutation

end WantedExt.Biology.CisQTLBetaApproximationWanted
