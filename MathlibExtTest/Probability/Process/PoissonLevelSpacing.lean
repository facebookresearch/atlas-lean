/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.PoissonLevelSpacing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-! Tests for Poisson level spacing of decoupled diagonal matrices: the unfolded process of
concrete entries, a sequence that does not converge in the vague sense (so the convergence is
not automatic), the first gap of a two-point configuration, i.i.d. standard Gaussian entries
satisfying the hypotheses (non-vacuity), and the spacing law of the constructed unit Poisson
process. -/

namespace MathlibExtTest.Probability.Process.PoissonLevelSpacing

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess Filter Topology
open WantedExt.Probability.PoissonLevelSpacingWanted
open scoped ENNReal NNReal CompactlySupported

/-! ### The unfolded process -/

/-- With `ρ = 1 / 2`, `E = 0` and the entries `X k = k`, the unfolded process for `N = 2` puts
its points at `2 · (1 / 2) · 1 = 1` and `2 · (1 / 2) · 2 = 2`. -/
example : unfoldedProcess (fun _ => (1 / 2 : ℝ)) 0 (fun k (_ : Unit) => (k : ℝ)) 2 () =
    Measure.dirac 1 + Measure.dirac 2 := by
  rw [unfoldedProcess, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by norm_num)]
  norm_num

/-! ### The convergence is not automatic -/

/-- The tent function `x ↦ max 0 (1 - |x|)`, continuous, supported in `[-1, 1]`, with value `1`
at `0`. -/
noncomputable def tent : ℝ →C_c ℝ where
  toFun x := max 0 (1 - |x|)
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_
    refine max_eq_left ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith

/-- A constant point mass at `0` does not converge to the empty configuration: the bounded
functional `μ ↦ min 1 (max 0 (∫ tent dμ))` is vaguely continuous, equal to `1` at `δ_0` and to
`0` at the zero measure. -/
example : ¬ ConvergesInDistributionVague (Measure.dirac ()) (fun _ _ => Measure.dirac (0 : ℝ))
    (Measure.dirac ()) (fun _ => (0 : Measure ℝ)) := by
  intro h
  let F : Measure ℝ → ℝ := fun μ => min 1 (max 0 (∫ x, tent x ∂μ))
  have hFc : @ContinuousOn _ _ vagueTopology _ F {μ | IsLocallyFiniteCounting μ} := by
    let _ : TopologicalSpace (Measure ℝ) := vagueTopology
    have hind : Continuous fun (μ : Measure ℝ) (f : ℝ →C_c ℝ) => ∫ x, f x ∂μ :=
      continuous_induced_dom
    have he : Continuous fun μ : Measure ℝ => ∫ x, tent x ∂μ := (continuous_apply tent).comp hind
    exact (continuous_const.min (continuous_const.max he)).continuousOn
  have hb : ∃ C : ℝ, ∀ μ, |F μ| ≤ C :=
    ⟨1, fun μ => by
      rw [abs_le]
      constructor
      · exact le_min (by norm_num) ((by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _))
      · exact min_le_left _ _⟩
  have hlim := h F hb hFc
  have h1 : F (Measure.dirac 0) = 1 := by
    simp [F, integral_dirac, tent]
  have h0 : F 0 = 0 := by
    simp [F]
  simp only [integral_dirac, h1, h0] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-! ### The gaps of a two-point configuration -/

/-- Points at `1` and `3`, as a random measure on a one-point space. -/
noncomputable def twoPoints : Unit → Measure ℝ := fun _ => Measure.dirac 1 + Measure.dirac 3

lemma countFrom_twoPoints (t : ℝ≥0) :
    countFrom twoPoints 0 t () = (if 1 ≤ t then 1 else 0) + (if 3 ≤ t then 1 else 0) := by
  have h1 : (1 : ℝ) ∈ Set.Ioc 0 (0 + (t : ℝ)) ↔ 1 ≤ t := by
    rw [Set.mem_Ioc, zero_add]
    exact ⟨fun h => by exact_mod_cast h.2, fun h => ⟨one_pos, by exact_mod_cast h⟩⟩
  have h3 : (3 : ℝ) ∈ Set.Ioc 0 (0 + (t : ℝ)) ↔ 3 ≤ t := by
    rw [Set.mem_Ioc, zero_add]
    exact ⟨fun h => by exact_mod_cast h.2, fun h => ⟨by norm_num, by exact_mod_cast h⟩⟩
  simp only [countFrom, twoPoints, add_apply, Measure.dirac_apply' _ measurableSet_Ioc,
    Set.indicator_apply, Pi.one_apply, h1, h3]
  split_ifs <;> norm_num

lemma hittingTime_one_twoPoints : hittingTime (countFrom twoPoints 0) 1 () = 1 := by
  have hset : {t : ℝ≥0 | 1 ≤ countFrom twoPoints 0 t ()} = Set.Ici 1 := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, countFrom_twoPoints]
    by_cases h1 : 1 ≤ t
    · simp [h1]
    · have h3 : ¬ 3 ≤ t := fun h => h1 (le_trans (by norm_num) h)
      simp [h1, h3]
  rw [hittingTime, hset, csInf_Ici]

lemma hittingTime_two_twoPoints : hittingTime (countFrom twoPoints 0) 2 () = 3 := by
  have hset : {t : ℝ≥0 | 2 ≤ countFrom twoPoints 0 t ()} = Set.Ici 3 := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, countFrom_twoPoints]
    by_cases h3 : 3 ≤ t
    · have h1 : 1 ≤ t := le_trans (by norm_num) h3
      simp [h1, h3]
    · split_ifs <;> simp_all
  rw [hittingTime, hset, csInf_Ici]

/-- To the right of `0`, the gap between the first and second points `1` and `3` is `2`: this is
the first of the spacings `interarrival (countFrom η a) (k + 1)` that the theorem describes. -/
example : interarrival (countFrom twoPoints 0) 1 () = 2 := by
  rw [interarrival, hittingTime_two_twoPoints, hittingTime_one_twoPoints]
  norm_num

/-! ### Non-vacuity -/

/-- I.i.d. standard Gaussian entries, with `ρ` the standard Gaussian density and `E = 0`, satisfy
the hypotheses: their unfolded processes converge to every unit Poisson process. -/
example {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (η : Ω' → Measure ℝ)
    (hη : IsUnitPoissonProcess P' η) :
    ConvergesInDistributionVague (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (unfoldedProcess (gaussianPDFReal 0 1) 0 fun k ω => ω k) P' η := by
  refine convergesInDistributionVague_unfoldedProcess _ _ _ _
    (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id) (fun k => ?_) ?_
    (gaussianPDFReal_pos 0 1 0 one_ne_zero) P' η hη
  · refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  · rw [gaussianPDFReal_def]
    fun_prop

/-- A unit Poisson process exists, and the gap between the first and second points to the right
of `0` has the exponential law of rate `1`. -/
example : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (η : Ω' → Measure ℝ),
    IsUnitPoissonProcess P' η ∧
      HasLaw (fun ω => interarrival (countFrom η 0) 1 ω) (expMeasure 1) P' := by
  obtain ⟨Ω', _, P', η, hη⟩ := decoupledDiagonal_poissonLevelSpacing.{0, 0, 0}.1
  exact ⟨Ω', _, P', η, hη, (decoupledDiagonal_poissonLevelSpacing.{0, 0, 0}.2.2.1 P' η hη 0).2 0⟩

end MathlibExtTest.Probability.Process.PoissonLevelSpacing
