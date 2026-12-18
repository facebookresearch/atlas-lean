/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Coalescent.UniformClockTreePrior
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the uniform clock-tree prior with dated tips

Four tips have ages 0, 1, 2, and 3, with a uniform root density on (4, 5).
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open WantedExt.Biology.UniformClockTreePriorWanted

private def dated (i : Fin 4) : ℝ := i.val

private noncomputable def rootDensity : ℝ → ℝ :=
  (Set.Ioo (4 : ℝ) 5).indicator (fun _ => 1)

private theorem rootDensity_measurable : Measurable rootDensity :=
  measurable_const.indicator measurableSet_Ioo

private theorem rootDensity_nonneg (u : ℝ) : 0 ≤ rootDensity u := by
  classical
  simp only [rootDensity, Set.indicator]
  split <;> norm_num

private theorem rootDensity_integrable : Integrable rootDensity volume := by
  rw [rootDensity, integrable_indicator_iff measurableSet_Ioo]
  apply integrableOn_const
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  · simp

private theorem rootDensity_normalized : ∫ u, rootDensity u = 1 := by
  change ∫ u, (Set.Ioo (4 : ℝ) 5).indicator (1 : ℝ → ℝ) u = 1
  rw [integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Ioo_of_le (by norm_num : (4 : ℝ) ≤ 5)]
  norm_num

private theorem oldestTip_dated : oldestTip dated = 3 := by
  have hne : List.ofFn dated ≠ [] := by simp
  rw [oldestTip, List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_ofFn]
  norm_num [dated]

private theorem rootTail_dated : rootTail rootDensity dated = 1 := by
  rw [rootTail, oldestTip_dated, rootDensity, setIntegral_indicator measurableSet_Ioo]
  have hsub : Set.Ioo (4 : ℝ) 5 ⊆ Set.Ioi 3 := fun _ hu =>
    lt_trans (by norm_num) hu.1
  rw [Set.inter_eq_right.mpr hsub, setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

private theorem datedResult :
    (∀ (f : Fin 4 → TipAgePrior) (extant : Finset (Fin 4)),
      iIndepFun (fun i b => b i) (tipLaw f extant) ∧
      ∀ i, HasLaw (fun b => b i)
        (if i ∈ extant then Measure.dirac 0 else ((f i).val : Measure ℝ)) (tipLaw f extant)) ∧
    (∀ b : Fin 4 → ℝ, (tipOrder b).Perm (List.finRange 4) ∧ Monotone (sortedTips b)) ∧
    IsProbabilityMeasure (generatedLaw rootDensity dated) ∧
    Measurable (treeDensity rootDensity dated) ∧
    generatedLaw rootDensity dated =
      (referenceMeasure 4).withDensity (treeDensity rootDensity dated) ∧
    (∀ tree : RankedClockTree 4,
      (∃ i, availableDraws dated tree.1.2 i < i.val + 1) → treeDensity rootDensity dated tree = 0) ∧
    (∀ r : ℝ, 0 < r →
      fixedRootLaw (fun _ : Fin 4 => 0) r =
        (Measure.map sortInterior
          (Measure.pi fun _ : Fin 2 => cond volume (Set.Ioo 0 r))).prod (randomJoining 4)) :=
  uniformClockTreePrior_density 4 (by decide) dated
    (fun _ _ hij => Nat.cast_le.mpr hij) (fun _ => Nat.cast_nonneg _)
    rootDensity rootDensity_measurable rootDensity_nonneg rootDensity_integrable
    rootDensity_normalized (by rw [rootTail_dated]; norm_num)

private noncomputable def fossilPrior : TipAgePrior :=
  ⟨⟨Measure.dirac 2, inferInstance⟩, by
    change Measure.dirac (2 : ℝ) (Set.Ici 0) = 1
    rw [Measure.dirac_apply' _ measurableSet_Ici]
    simp⟩

example : iIndepFun (fun i (b : Fin 4 → ℝ) => b i) (tipLaw (fun _ => fossilPrior) {0}) :=
  (datedResult.1 (fun _ => fossilPrior) {0}).1

example : HasLaw (fun (b : Fin 4 → ℝ) => b 0) (Measure.dirac 0)
    (tipLaw (fun _ => fossilPrior) {0}) := by
  simpa using (datedResult.1 (fun _ => fossilPrior) {0}).2 0

example : HasLaw (fun (b : Fin 4 → ℝ) => b 1) (Measure.dirac 2)
    (tipLaw (fun _ => fossilPrior) {0}) := by
  have hne : (1 : Fin 4) ≠ 0 := by decide
  simpa [fossilPrior, hne] using (datedResult.1 (fun _ => fossilPrior) {0}).2 1

example : (tipOrder (fun i => -dated i)).Perm (List.finRange 4) ∧
    Monotone (sortedTips (fun i => -dated i)) :=
  datedResult.2.1 _

private theorem dated_density_mass :
    ((referenceMeasure 4).withDensity (treeDensity rootDensity dated)) Set.univ = 1 := by
  have h := datedResult.2.2
  rw [← h.2.2.1]
  exact h.1.measure_univ

example : Measurable (treeDensity rootDensity dated) :=
  datedResult.2.2.2.1

example : ∃ tree : RankedClockTree 4, orderedAges dated tree.1 ∧
    compatible dated tree.1 tree.2 ∧ feasibleAges dated tree.1.2 ∧
      0 < treeDensity rootDensity dated tree := by
  have hpositive : ∃ tree, 0 < treeDensity rootDensity dated tree := by
    by_contra! h
    have hz : treeDensity rootDensity dated = 0 :=
      funext fun tree => le_antisymm (h tree) bot_le
    have hm := dated_density_mass
    rw [hz, withDensity_zero] at hm
    simp at hm
  obtain ⟨⟨c, H⟩, h⟩ := hpositive
  by_cases hs : orderedAges dated c ∧ compatible dated c H ∧ feasibleAges dated c.2
  · exact ⟨(c, H), hs.1, hs.2.1, hs.2.2, h⟩
  · simp [treeDensity, hs] at h

private noncomputable def earlyInterior (i : Fin 2) : ℝ := if i = 0 then 1 / 2 else 5 / 2

private theorem noDrawsAtFirstMerger : availableDraws dated earlyInterior 0 = 0 := by
  classical
  unfold availableDraws
  have hz (i : Fin (4 - 2)) : ¬ intervalLower dated i < earlyInterior 0 := by
    have hi : (1 : ℝ) ≤ intervalLower dated i := by
      change _ ≤ ((i.val + 1 : ℕ) : ℝ)
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.val)
    exact not_lt_of_ge (le_trans (by norm_num [earlyInterior]) hi)
  simp [hz]

example (H : RankedHistory 4) :
    treeDensity rootDensity dated ((9 / 2, earlyInterior), H) = 0 := by
  apply datedResult.2.2.2.2.2.1
  exact ⟨0, by rw [noDrawsAtFirstMerger]; decide⟩

example :
    fixedRootLaw (fun _ : Fin 4 => 0) 4 =
      (Measure.map sortInterior
        (Measure.pi fun _ : Fin 2 => cond volume (Set.Ioo 0 4))).prod (randomJoining 4) :=
  datedResult.2.2.2.2.2.2 4 (by norm_num)
