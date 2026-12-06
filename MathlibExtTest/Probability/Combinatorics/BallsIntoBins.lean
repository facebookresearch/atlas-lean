/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.BallsIntoBins

@[expose] public section

namespace MathlibExt.Probability.Combinatorics.BallsIntoBins

open Finset MeasureTheory ProbabilityTheory

#check @load
#check @maxLoad
#check @le_maxLoad_iff
#check @natCast_load_eq
#check @natCast_maxLoad_eq
#check @card_le_load_le
#check @uniformOn_le_load_le
#check @uniformOn_exists_le_load_le
#check @measureReal_exists_le_load_le_exp
#check @measureReal_exists_le_load_le_rpow
#check @exists_eventually_measureReal_exists_le_load_le
#check @measureReal_lt_maxLoad_le_inv
#check @eventually_measureReal_lt_maxLoad_le_inv
#check @map_eq_uniformOn
#check @measureReal_exists_le_load_le_rpow_of_iIndepFun

example : load (fun _ : Fin 3 => (0 : Fin 3)) 0 = 3 := by decide
example : maxLoad (fun _ : Fin 3 => (0 : Fin 3)) = 3 := by decide
example : ∀ j : Fin 3, load (id : Fin 3 → Fin 3) j = 1 := by decide
example : maxLoad (id : Fin 3 → Fin 3) = 1 := by decide
example : (univ.filter (fun f : Fin 3 → Fin 3 => ∃ j, 2 ≤ load f j)).card = 21 := by
  decide
example : maxLoad (Fin.elim0 : Fin 0 → Fin 3) = 0 := by decide
example : (2 ≤ maxLoad (fun _ : Fin 3 => (0 : Fin 3))) ↔
    (∃ j : Fin 3, 2 ≤ load (fun _ : Fin 3 => (0 : Fin 3)) j) := by
  decide
example : (3 ≤ maxLoad (id : Fin 3 → Fin 3)) ↔
    (∃ j : Fin 3, 3 ≤ load (id : Fin 3 → Fin 3) j) := by
  decide
example : (2 ≤ maxLoad (fun _ : Fin 3 => (0 : Fin 3))) ↔
    (∃ j : Fin 3, 2 ≤ load (fun _ : Fin 3 => (0 : Fin 3)) j) :=
  le_maxLoad_iff (by decide) _
example : (3 ≤ maxLoad (id : Fin 3 → Fin 3)) ↔
    (∃ j : Fin 3, 3 ≤ load (id : Fin 3 → Fin 3) j) :=
  le_maxLoad_iff (by decide) _
example : 2 ≤ maxLoad (fun _ : Fin 3 => (0 : Fin 3)) := by decide
example : ¬3 ≤ maxLoad (id : Fin 3 → Fin 3) := by decide
example : #{f : Fin 3 → Fin 3 | 2 ≤ load f 0} = 7 := by decide
example : 7 ≤ Nat.choose 3 2 * 3 ^ (3 - 2) := by decide
example : #{f : Fin 2 → Fin 2 | 2 ≤ load f 0} = 1 := by decide
example : #{f : Fin 3 → Fin 3 | 2 ≤ load f 0} ≤ Nat.choose 3 2 * 3 ^ (3 - 2) :=
  card_le_load_le 3 3 2 0
example : ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Fin 3))
    {f | 2 ≤ load f 0} ≤ Nat.choose 2 2 / (3 : ENNReal) ^ 2 :=
  uniformOn_le_load_le 2 3 2 0
example : ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Fin 3))
    {f | 2 ≤ load f 0} ≤ 1 / 9 := by
  calc ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Fin 3)) {f | 2 ≤ load f 0}
      ≤ Nat.choose 2 2 / (3 : ENNReal) ^ 2 := uniformOn_le_load_le 2 3 2 0
    _ = 1 / 9 := by norm_num
example : ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Fin 3))
    {f | ∃ j, 2 ≤ load f j} ≤ 3 * (Nat.choose 2 2 / (3 : ENNReal) ^ 2) :=
  uniformOn_exists_le_load_le 2 3 2
example : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3 → Fin 3))).real
    {f | ∃ j, 2 ≤ load f j} ≤ 3 * (Real.exp 1 / 2) ^ 2 :=
  measureReal_exists_le_load_le_exp 3 2
example : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3 → Fin 3))).real
    {f | ∃ j, ((1 : ℝ) + 2) * Real.log 3 / Real.log (Real.log 3) ≤ load f j} ≤
    (3 : ℝ) ^ (-1 : ℝ) := by
  exact_mod_cast measureReal_exists_le_load_le_rpow le_rfl zero_le_one

example : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3 → Fin 3))).real
    {f | 3 * Real.log 3 / Real.log (Real.log 3) < maxLoad f} ≤ 1 / 3 := by
  exact_mod_cast measureReal_lt_maxLoad_le_inv le_rfl

example : (Measure.pi fun _ : Fin 3 =>
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).real
    {ω | ∃ j, ((1 : ℝ) + 2) * Real.log 3 / Real.log (Real.log 3) ≤
      load (fun i => ω i) j} ≤ (3 : ℝ) ^ (-1 : ℝ) := by
  have hX : ∀ i : Fin 3, AEMeasurable (fun ω : Fin 3 → Fin 3 => ω i)
      (Measure.pi fun _ : Fin 3 =>
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) :=
    fun i => (measurable_pi_apply i).aemeasurable
  have hind : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → Fin 3) => ω i)
      (Measure.pi fun _ : Fin 3 =>
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hunif : ∀ i : Fin 3, (Measure.pi fun _ : Fin 3 =>
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).map (fun ω => ω i) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)) :=
    fun i => (measurePreserving_eval _ i).map_eq
  exact_mod_cast measureReal_exists_le_load_le_rpow_of_iIndepFun hX hind hunif
    le_rfl zero_le_one
end MathlibExt.Probability.Combinatorics.BallsIntoBins
