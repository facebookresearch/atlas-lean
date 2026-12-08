/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.MulticlassWeakLearning
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tests for the multiclass weak learning condition

* With binary labels and the list of both labels, the `γ`-BRG condition for a probability measure
  is the classical weak learning condition `Pr[h(x) = y] ≥ 1/2 + γ`.
* A list function whose lists almost never contain the label makes the condition hold for every
  hypothesis, and the condition for `γ` implies the condition for every smaller `γ'`.
* The learning rule that outputs `c` and ignores its examples satisfies the `1/2`-BRG condition for
  the class `{c}`, and a learning rule whose output is correct on every point of a sample satisfies
  the empirical `1/2`-BRG condition for that sample, at every confidence.
-/

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- With labels in `Bool` and the list `[false, true]` at every point, the `γ`-BRG condition for a
probability measure is `Pr[h(x) = y] ≥ 1/2 + γ`. -/
example (γ : ℝ) (D : Measure (X × Bool)) [IsProbabilityMeasure D] (h : X → Bool) :
    IsBRG γ (fun _ => ![false, true]) D h ↔ 1 / 2 + γ ≤ D.real {p : X × Bool | h p.1 = p.2} := by
  have hall : {p : X × Bool | ∃ j, ![false, true] j = p.2} = Set.univ := by
    ext p
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    cases hp : p.2
    · exact ⟨0, by simp [hp]⟩
    · exact ⟨1, by simp [hp]⟩
  rw [IsBRG, hall, probReal_univ, mul_one]
  norm_num

/-- If the lists almost never contain the label, every hypothesis satisfies the condition. -/
example (γ : ℝ) {k : ℕ} (μ : X → Fin k → Y) (D : Measure (X × Y)) (h : X → Y)
    (h0 : D.real {p : X × Y | ∃ j, μ p.1 j = p.2} = 0) : IsBRG γ μ D h := by
  rw [IsBRG, h0, mul_zero]
  exact measureReal_nonneg

/-- The condition for `γ` implies the condition for every `γ' ≤ γ`. -/
example {γ γ' : ℝ} (hγ : γ' ≤ γ) {k : ℕ} (μ : X → Fin k → Y) (D : Measure (X × Y))
    (h : X → Y) (hh : IsBRG γ μ D h) : IsBRG γ' μ D h :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg) hh

/-- The rule that outputs `c`, whatever its examples and list function, satisfies the `1/2`-BRG
condition for `{c}`: under a realizable distribution, `Pr[c(x) = y] = 1`, and
`(1/k + 1/2) Pr[y ∈ μ(x)] ≤ 1` for `k ≥ 2`. -/
example (c : X → Y) : SatisfiesBRG (1 / 2) {c} (fun {_ _} _ _ => c) := by
  refine ⟨fun _ => 0, fun δ D _ hD k hk μ => ?_⟩
  obtain ⟨h, hh, herr⟩ := hD
  rw [Set.mem_singleton_iff] at hh
  subst hh
  have hcorrect : D.real {p : X × Y | h p.1 = p.2} = 1 := by
    refine le_antisymm measureReal_le_one ?_
    have hsplit : (Set.univ : Set (X × Y)) ⊆
        {p : X × Y | h p.1 = p.2} ∪ {p : X × Y | h p.1 ≠ p.2} := fun p _ => em _
    have h1 := (measure_mono (μ := D) hsplit).trans (measure_union_le _ _)
    rw [measure_univ] at h1
    have h2 : D {p : X × Y | h p.1 ≠ p.2} = 0 := herr
    rw [h2, add_zero] at h1
    rw [measureReal_def]
    simpa using ENNReal.toReal_mono (measure_ne_top D _) h1
  have hk' : (1 : ℝ) / k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : 1 * 2 ≤ 1 * k)
  have hgood : IsBRG (1 / 2) μ D h := by
    rw [IsBRG, hcorrect]
    calc (1 / k + 1 / 2) * D.real {p : X × Y | ∃ j, μ p.1 j = p.2}
        ≤ 1 * 1 := mul_le_mul (by linarith) measureReal_le_one measureReal_nonneg (by norm_num)
      _ = 1 := one_mul 1
  have hempty : {S : LabeledSample X Y 0 | ¬ IsBRG (1 / 2) μ D h} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hgood
  rw [hempty, measure_empty]
  exact zero_le

/-- A rule whose output is correct at every point of the sample `S` satisfies the empirical
`1/2`-BRG condition for `S`: its left side is `∑ pᵢ = 1`, and the right side is at most
`(1/k + 1/2) ∑ pᵢ ≤ 1` for `k ≥ 2`. -/
example {m : ℕ} (S : LabeledSample X Y m) (h : X → Y) (hS : ∀ i, h (S i).1 = (S i).2)
    (δ : Set.Ioo (0 : ℝ≥0) 1) :
    SatisfiesEmpiricalBRG (1 / 2) δ S (fun {_ _} _ _ => h) := by
  refine ⟨0, fun p k hk μ => ?_⟩
  have h1 : ∑ i, p i = 1 := (tsum_fintype (fun i => p i)).symm.trans p.tsum_coe
  have hsum : ∑ i, (p i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i), h1]
    simp
  have hleft : ∑ i, (p i).toReal * {i : Fin m | h (S i).1 = (S i).2}.indicator 1 i = 1 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.indicator_of_mem (show i ∈ {i : Fin m | h (S i).1 = (S i).2} from hS i)]
    simp
  have hright : ∑ i, (p i).toReal *
      {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator 1 i ≤ 1 := by
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h01 : {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator (1 : Fin m → ℝ) i ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) i
    nlinarith [ENNReal.toReal_nonneg (a := p i)]
  have hk' : (1 : ℝ) / k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : 1 * 2 ≤ 1 * k)
  have hgood : (1 / k + 1 / 2) * ∑ i, (p i).toReal *
        {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator 1 i ≤
      ∑ i, (p i).toReal * {i : Fin m | h (S i).1 = (S i).2}.indicator 1 i := by
    rw [hleft]
    have hnn : 0 ≤ ∑ i, (p i).toReal *
        {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator (1 : Fin m → ℝ) i :=
      Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) i)
    nlinarith
  have hempty : {T : LabeledSample X Y 0 |
      ¬ ((1 / k + 1 / 2) * ∑ i, (p i).toReal *
            {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator 1 i ≤
          ∑ i, (p i).toReal * {i : Fin m | h (S i).1 = (S i).2}.indicator 1 i)} = ∅ := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hgood
  rw [hempty, measure_empty]
  exact zero_le

end Cslib.MachineLearning.PACLearning
