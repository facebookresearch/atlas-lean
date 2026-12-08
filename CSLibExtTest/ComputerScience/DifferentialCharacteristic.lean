/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.DifferentialCharacteristic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Differential transition probability and differential characteristics (tests)

Concrete checks: the table entry and count recovery for the identity function at a
nonzero input difference on one bit (`dtp_id_spec`) with its computed value
(`dtp_id_one`); the same for a nonlinear map on two bits whose difference count is
strictly between `0` and `2 ^ 2` (`dtp_F2_spec`, `dtp_F2_filter`, `dtp_F2_count`,
`dtp_F2_count_bounds`, `dtp_F2_entry`, `dtp_F2_recover`); a one-round characteristic
from explicit boundary differences (`d1_isChar`) with both boundaries recovered from
the witness (`d1_link`); the adjacent-round criterion on a matching two-round
sequence (`d2_isChar`) and a mismatched one (`d2bad_notChar`); the two-active-box
product estimate for independent transition events (`two_box_estimate`); and the
product estimate with one inactive box, where the event intersection and the estimate
reduce to the single active box (`inactive_box_estimate`).
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.DifferentialCharacteristic

open Cslib.Crypto.SymmetricKey
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Table entry and count recovery for the identity on one bit at difference `1 → 1`. -/
theorem dtp_id_spec : differentialTransitionProb (id : BitVec 1 → BitVec 1) 1 1
      = (Finset.univ.filter (fun (x : BitVec 1) => id x ^^^ id (x ^^^ 1) = 1)).card
        / (2 : ℚ) ^ 1 ∧
    differentialTransitionProb (id : BitVec 1 → BitVec 1) 1 1 * (2 : ℚ) ^ 1
      = (Finset.univ.filter (fun (x : BitVec 1) => id x ^^^ id (x ^^^ 1) = 1)).card :=
  differentialTransition_characteristic.{0, 0}.1 1 1 le_rfl id 1 1

/-- The identity on one bit has transition probability one at difference `1 → 1`. -/
theorem dtp_id_one : differentialTransitionProb (id : BitVec 1 → BitVec 1) 1 1 = 1 := by
  have hpred : ∀ x ∈ (Finset.univ : Finset (BitVec 1)), id x ^^^ id (x ^^^ 1) = 1 := by
    intro x _
    change x ^^^ (x ^^^ 1) = 1
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [differentialTransitionProb, Finset.filter_true_of_mem hpred, Finset.card_univ,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec, pow_one, pow_one, Nat.cast_two,
    div_self two_ne_zero]

/-- A nonlinear map on two bits: `x &&& (x <<< 1)` sends `0, 1, 2, 3` to `0, 0, 0, 2`. -/
def F2 : BitVec 2 → BitVec 2 := fun x => x &&& (x <<< 1)

/-- Table entry and count recovery for the nonlinear map at difference `1 → 0`. -/
theorem dtp_F2_spec : differentialTransitionProb F2 1 0
      = (Finset.univ.filter (fun (x : BitVec 2) => F2 x ^^^ F2 (x ^^^ 1) = 0)).card
        / (2 : ℚ) ^ 2 ∧
    differentialTransitionProb F2 1 0 * (2 : ℚ) ^ 2
      = (Finset.univ.filter (fun (x : BitVec 2) => F2 x ^^^ F2 (x ^^^ 1) = 0)).card :=
  differentialTransition_characteristic.{0, 0}.1 2 2 (by decide) F2 1 0

/-- Exactly the inputs `0` and `1` produce the difference `1 → 0` for the nonlinear map. -/
theorem dtp_F2_filter :
    Finset.univ.filter (fun (x : BitVec 2) => F2 x ^^^ F2 (x ^^^ 1) = 0) = {0, 1} := by
  decide

/-- Two inputs produce the difference `1 → 0` for the nonlinear map. -/
theorem dtp_F2_count :
    (Finset.univ.filter (fun (x : BitVec 2) => F2 x ^^^ F2 (x ^^^ 1) = 0)).card = 2 := by
  decide

/-- The difference count is strictly between `0` and `2 ^ 2`. -/
theorem dtp_F2_count_bounds :
    0 < (Finset.univ.filter (fun (x : BitVec 2) => F2 x ^^^ F2 (x ^^^ 1) = 0)).card ∧
      (Finset.univ.filter (fun (x : BitVec 2) => F2 x ^^^ F2 (x ^^^ 1) = 0)).card
        < 2 ^ 2 := by
  rw [dtp_F2_count]
  decide

/-- The nonlinear map has transition probability one half at difference `1 → 0`. -/
theorem dtp_F2_entry : differentialTransitionProb F2 1 0 = 1 / 2 := by
  rw [dtp_F2_spec.1, dtp_F2_count]
  norm_num

/-- Multiplying the entry by `2 ^ 2` recovers the difference count `2`. -/
theorem dtp_F2_recover : differentialTransitionProb F2 1 0 * (2 : ℚ) ^ 2 = 2 := by
  rw [dtp_F2_entry]
  norm_num

/-- One-bit widths for the one-round test. -/
def w1 : Fin 2 → ℕ := fun _ => 1

/-- A one-round nonzero difference pair. -/
def d1 : (i : Fin 1) → BitVec (w1 i.castSucc) × BitVec (w1 i.succ) := fun _ => (1, 1)

/-- The nonzero pair forms a characteristic with boundary differences `1, 1`. -/
theorem d1_isChar : IsDifferentialCharacteristic d1 :=
  (differentialTransition_characteristic.{0, 0}.2.1 1 w1 d1).mpr ⟨fun _ => 1, fun _ => rfl⟩

/-- A characteristic witness for the pair determines both its boundary differences. -/
theorem d1_link (h : IsDifferentialCharacteristic d1) :
    ∃ Δ : (j : Fin 2) → BitVec (w1 j), (d1 0).1 = Δ 0 ∧ (d1 0).2 = Δ 1 := by
  obtain ⟨Δ, hΔ⟩ := (differentialTransition_characteristic.{0, 0}.2.1 1 w1 d1).mp h
  have hcast : (0 : Fin 1).castSucc = 0 := by decide
  have hsucc : (0 : Fin 1).succ = 1 := by decide
  have h0 := hΔ 0
  rw [hcast, hsucc] at h0
  exact ⟨Δ, congrArg Prod.fst h0, congrArg Prod.snd h0⟩

/-- One-bit widths for the two-round tests. -/
def w2 : Fin 3 → ℕ := fun _ => 1

/-- A two-round sequence with matching middle difference. -/
def d2 : (i : Fin 2) → BitVec (w2 i.castSucc) × BitVec (w2 i.succ) :=
  fun i => if i = 0 then (1, 1) else (1, 0)

/-- A two-round sequence with mismatched middle difference. -/
def d2bad : (i : Fin 2) → BitVec (w2 i.castSucc) × BitVec (w2 i.succ) :=
  fun i => if i = 0 then (1, 1) else (0, 0)

/-- The matching sequence satisfies the adjacent-round condition. -/
theorem d2_adjacent : ∀ i : Fin 1, (d2 i.castSucc).2 = (d2 i.succ).1 := by
  rw [Fin.forall_fin_one]
  decide

/-- The matching sequence forms a characteristic. -/
theorem d2_isChar : IsDifferentialCharacteristic d2 :=
  (differentialTransition_characteristic.{0, 0}.2.2.1 1 w2 d2).mpr d2_adjacent

/-- The mismatched sequence forms no characteristic. -/
theorem d2bad_notChar : ¬ IsDifferentialCharacteristic d2bad := by
  rw [differentialTransition_characteristic.{0, 0}.2.2.1 1 w2 d2bad, Fin.forall_fin_one]
  decide

/-- One-bit input widths for the two-box test. -/
def n2 : Fin 2 → ℕ := fun _ => 1

/-- One-bit output widths for the two-box test. -/
def m2 : Fin 2 → ℕ := fun _ => 1

/-- Identity S-boxes for the two-box test. -/
def S2 : (i : Fin 2) → BitVec (n2 i) → BitVec (m2 i) := fun _ => id

/-- Nonzero input differences for the two-box test. -/
def a2 : (i : Fin 2) → BitVec (n2 i) := fun _ => 1

/-- Nonzero output differences for the two-box test. -/
def b2 : (i : Fin 2) → BitVec (m2 i) := fun _ => 1

/-- One is a nonzero one-bit word. -/
theorem one_ne_zero : (1 : BitVec 1) ≠ 0 := by decide

/-- Both boxes are active, so the active set is everything. -/
theorem active_univ : Finset.univ.filter (fun i : Fin 2 => a2 i ≠ 0) = Finset.univ := by
  apply Finset.filter_true_of_mem
  intro i _
  exact one_ne_zero

/-- With two active boxes, independent transition events intersect to the product estimate. -/
theorem two_box_estimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Fin 2 → Set Ω)
    (h_inactive : ∀ i, a2 i = 0 → b2 i = 0) (h_meas : ∀ i, MeasurableSet (E i))
    (h_indep : iIndepSet (fun i : { i : Fin 2 // a2 i ≠ 0 } => E i.val) μ)
    (h_prob : ∀ i, a2 i ≠ 0 → μ (E i) =
      ENNReal.ofReal ((differentialTransitionProb (S2 i) (a2 i) (b2 i) : ℚ) : ℝ)) :
    μ (E 0 ⊓ E 1) = ENNReal.ofReal (((differentialTransitionProb (S2 0) (a2 0) (b2 0)
      * differentialTransitionProb (S2 1) (a2 1) (b2 1) : ℚ)) : ℝ) := by
  have hmain := differentialTransition_characteristic.2.2.2 (Fin 2) Ω n2 m2 S2 a2 b2 μ E
    h_inactive h_meas h_indep h_prob
  have hset : (⋂ i ∈ (Finset.univ : Finset (Fin 2)), E i) = E 0 ⊓ E 1 := by
    ext x
    simp
  have hest : differentialCharacteristicEstimate n2 m2 S2 a2 b2
      = differentialTransitionProb (S2 0) (a2 0) (b2 0)
        * differentialTransitionProb (S2 1) (a2 1) (b2 1) := by
    unfold differentialCharacteristicEstimate
    rw [active_univ]
    exact Fin.prod_univ_two _
  rw [active_univ, hset, hest] at hmain
  exact hmain

/-- Input differences with box `1` inactive. -/
def a2i : (i : Fin 2) → BitVec (n2 i) := fun i => if i = 0 then 1 else 0

/-- Output differences vanishing on the inactive box. -/
def b2i : (i : Fin 2) → BitVec (m2 i) := fun i => if i = 0 then 1 else 0

/-- With box `1` inactive, the active set is the singleton `{0}`. -/
theorem active_singleton :
    Finset.univ.filter (fun i : Fin 2 => a2i i ≠ 0) = {0} := by
  decide

/-- With one inactive box, independent transition events intersect to the single
active entry: the inactive box contributes neither an event nor a factor. -/
theorem inactive_box_estimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Fin 2 → Set Ω)
    (h_inactive : ∀ i, a2i i = 0 → b2i i = 0) (h_meas : ∀ i, MeasurableSet (E i))
    (h_indep : iIndepSet (fun i : { i : Fin 2 // a2i i ≠ 0 } => E i.val) μ)
    (h_prob : ∀ i, a2i i ≠ 0 → μ (E i) =
      ENNReal.ofReal ((differentialTransitionProb (S2 i) (a2i i) (b2i i) : ℚ) : ℝ)) :
    μ (E 0) =
      ENNReal.ofReal ((differentialTransitionProb (S2 0) (a2i 0) (b2i 0) : ℚ) : ℝ) := by
  have hmain := differentialTransition_characteristic.2.2.2 (Fin 2) Ω n2 m2 S2 a2i b2i μ E
    h_inactive h_meas h_indep h_prob
  have hset : (⋂ i ∈ ({0} : Finset (Fin 2)), E i) = E 0 := by
    ext x
    simp
  have hest : differentialCharacteristicEstimate n2 m2 S2 a2i b2i
      = differentialTransitionProb (S2 0) (a2i 0) (b2i 0) := by
    unfold differentialCharacteristicEstimate
    rw [active_singleton]
    exact Finset.prod_singleton _ 0
  rw [active_singleton, hset, hest] at hmain
  exact hmain

end CSLibExtTest.ComputerScience.DifferentialCharacteristic
