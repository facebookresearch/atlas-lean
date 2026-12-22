/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.ExplorationPrefixBias
import MathlibExt.Probability.BranchingProcess.Binary
import Mathlib.Tactic

/-!
# Prefix laws under a binary offspring model

With two roots and four vertices, a leaf can be the first degree. There are four equiprobable
endpoint allocations but only two first-passage words. The same example occurs as a noninitial
continuation of a five-vertex tree. An already dead prefix can have positive final queue size.
-/

noncomputable section

namespace MathlibExtTest.ExplorationPrefixBias

open MeasureTheory ProbabilityTheory MathlibExt.Probability.GaltonWatson Finset
open scoped ENNReal

private abbrev ν := binaryOffspring (1 / 2)
private instance : IsProbabilityMeasure ν :=
  binaryOffspring_isProbabilityMeasure (by norm_num) (by norm_num)
private abbrev iid (n : ℕ) := Measure.pi fun _ : Fin n ↦ ν
private abbrev F (k n : ℕ) := {z : Fin n → ℕ | ∑ i, z i + k = n ∧ IsFirstPassage k n z}
private abbrev W (k n : ℕ) := {z : Fin n → ℕ | ∑ i, z i + k = n}
private def w (d : ℕ) : ℚ := if d = 0 ∨ d = 2 then 1 / 2 else 0
private lemma prob d : ν.real {d} = (w d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | h0
  · norm_num [measureReal_def, binaryOffspring_apply_zero, w]
  rcases eq_or_ne d 2 with rfl | h2
  · norm_num [measureReal_def, binaryOffspring_apply_two, w]
  · simp [measureReal_def, binaryOffspring_apply_of_ne d h0 h2, w, h0, h2]
private lemma hit k n :
    hittingWeight (fun j ↦ ν.real {j}) k n = ((hittingWeight w k n : ℚ) : ℝ) := by
  simp [hittingWeight, prob]
private lemma sumlaw k n : walkWeight (fun j ↦ ν.real {j}) k n = ((walkWeight w k n : ℚ) : ℝ) := by
  simp [walkWeight, prob]

private lemma forest_root_leaf :
    (cond (iid 4) (F 2 4)).real {z | z 0 = 0} = 1 / 2 ∧
      (cond (iid 4) (W 2 4)).real {z | z 0 = 0} = 3 / 4 := by
  let x : Fin 1 → ℕ := fun _ ↦ 0
  have live : livePrefix 2 x := by decide +revert
  have h := prefix_weight_formulas ν (r := 3) (by decide) x live
  have e : {z : Fin 4 → ℕ | (fun i ↦ z (Fin.castAdd 3 i)) = x} = {z | z 0 = 0} := by
    ext z; change _ = x ↔ _; constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; fin_cases i; exact h
  change (cond (iid 4) (F 2 4)).real _ = _ ∧ (cond (iid 4) (W 2 4)).real _ = _ at h
  rw [e] at h; simp only [hit, sumlaw] at h
  simp only [x, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, prob,
    Finset.sum_const_zero, Nat.add_zero] at h
  have h13 : hittingWeight w 1 3 = 1 / 8 := by decide +kernel
  have h24 : hittingWeight w 2 4 = 1 / 8 := by decide +kernel
  have s13 : walkWeight w 1 3 = 3 / 8 := by decide +kernel
  have s24 : walkWeight w 2 4 = 1 / 4 := by decide +kernel
  norm_num [w, h13, h24, s13, s24] at h ⊢; exact h

-- After the root has two children, the next degree is zero with probability 1/2, not
-- the 3/4 from conditioning only on the total. The data on the root are the same.
example :
    let C := {z : Fin 5 → ℕ | z 0 = 2}
    (cond (cond (iid 5) (F 1 5)) C).real {z | z 1 = 0} = 1 / 2 ∧
    (cond (cond (iid 5) (W 1 5)) C).real {z | z 1 = 0} = 3 / 4 := by
  let x : Fin 1 → ℕ := fun _ ↦ 2
  have live : livePrefix 1 x := by decide +revert
  have pos : 0 < (iid 1).real {x} := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    norm_num [x, binaryOffspring_apply_two]
  have laws := continuation_laws ν (r := 4) (by decide) x live pos
  let C := {z : Fin 5 → ℕ | z 0 = 2}
  let T (z : Fin 5 → ℕ) (i : Fin 4) := z (Fin.natAdd 1 i)
  have e : {z : Fin 5 → ℕ | (fun i ↦ z (Fin.castAdd 4 i)) = x} = C := by
    ext z; change _ = x ↔ _; constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; fin_cases i; exact h
  have q : 1 + (∑ i, x i) - 1 = 2 := by simp [x]
  dsimp only at laws; rw [e, q] at laws
  have eval (P : Measure (Fin 5 → ℕ)) : P.real {z | z 1 = 0} = (P.map T).real {y | y 0 = 0} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (measurable_of_countable _) .of_discrete]; rfl
  change (cond (cond (iid 5) (F 1 5)) C).real _ = _ ∧ (cond (cond (iid 5) (W 1 5)) C).real _ = _
  rw [eval, eval, show (cond (cond (iid 5) (F 1 5)) C).map T = cond (iid 4) (F 2 4) from laws.1,
    show (cond (cond (iid 5) (W 1 5)) C).map T = cond (iid 4) (W 2 4) from laws.2]
  exact forest_root_leaf

-- The word 0,2,2 could end an allocation prefix, and would have two vertices waiting if
-- one only checked its sum. It cannot begin a one-root forest: its very first entry is a leaf.
example (μ : Measure ℕ) [IsFiniteMeasure μ] :
    let x := ![0, 2, 2]
    (cond (Measure.pi fun _ : Fin 5 ↦ μ) (F 1 5)).real
      {z | (fun i ↦ z (Fin.castAdd 2 i)) = x} = 0 := by
  let x := ![0, 2, 2]
  have dead : ¬ livePrefix 1 x := by decide +revert
  have h := prefix_probability μ (by decide : 0 < 1) (by decide : 0 < 2) x
  dsimp only at h; rw [prefixBias, ite_eq_right dead, zero_mul] at h; exact h

-- This is a real separation on positive-mass data, not an impossible allocation: the full
-- endpoint word (0,2,2,0,0) witnesses the cylinder under the binary input law.
example : 0 < (cond (iid 5) (W 1 5)).real
    {z | (fun i ↦ z (Fin.castAdd 2 i)) = ![0, 2, 2]} := by
  let y : Fin 5 → ℕ := ![0, 2, 2, 0, 0]
  let C : Set (Fin 5 → ℕ) := {z | (fun i ↦ z (Fin.castAdd 2 i)) = ![0, 2, 2]}
  have good : y ∈ W 1 5 ∩ C := by
    constructor
    · change (∑ i, y i) + 1 = 5; decide +revert
    · change (fun i ↦ y (Fin.castAdd 2 i)) = _; decide +revert
  have py : 0 < (iid 5).real {y} := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; apply Finset.prod_pos
    intro i _; fin_cases i <;> norm_num [y, binaryOffspring_apply_zero, binaryOffspring_apply_two]
  have pj := py.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr good))
  have ps := pj.trans_le (measureReal_mono (Set.inter_subset_left (s := W 1 5) (t := C)))
  change 0 < (cond (iid 5) (W 1 5)).real C
  rw [measureReal_def, cond_apply' (MeasurableSet.of_discrete : MeasurableSet C),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_pos (inv_pos.mpr ps) pj

-- The finite guard is decidable through a normal import, without choosing a classical decision.
example {m : ℕ} (k : ℕ) (x : Fin m → ℕ) : Decidable (livePrefix k x) := inferInstance

-- One child at every vertex cannot yield a two-vertex one-root forest. The conditioning
-- convention gives zero measures, not a normalized root-degree distribution.
example : let P := Measure.pi fun _ : Fin 2 => Measure.dirac (1 : ℕ)
    cond P (W 1 2) = 0 ∧ cond P (F 1 2) = 0 := by
  dsimp only
  have Pdir : (Measure.pi fun _ : Fin 2 => Measure.dirac (1 : ℕ)) =
      Measure.dirac (fun _ : Fin 2 => (1 : ℕ)) := by
    apply Measure.ext_of_singleton; intro z
    rw [Measure.pi_singleton, Fin.prod_univ_two]
    by_cases h0 : z 0 = 1 <;> by_cases h1 : z 1 = 1
    all_goals simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      funext_iff, Fin.forall_fin_two, eq_comm, h0, h1]
    simp [Ne.symm h0, Ne.symm h1]
  rw [Pdir]; constructor <;> apply cond_eq_zero_of_meas_eq_zero <;>
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete] <;> norm_num [W, F, Set.indicator_apply]

end MathlibExtTest.ExplorationPrefixBias
