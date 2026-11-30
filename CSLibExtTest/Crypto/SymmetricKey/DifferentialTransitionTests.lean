/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.DifferentialTransition
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-!
# Difference distribution table and characteristic tests

The small tables below are checked against hand-enumerated XOR fibers. The
round tests use three different boundary widths and both matching and mismatching pairs.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Cslib.Crypto.SymmetricKey

private def toyBox (x : BitVec 2) : BitVec 1 := if x = 3 then 1 else 0

-- For input difference 00 the four output differences are all 0.
example : differentialTransitionProb toyBox 0 0 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 0) = 0)).card = 4
    by decide]

example : differentialTransitionProb toyBox 0 1 = 0 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 0) = 1)).card = 0
    by decide]

-- For input difference 01, only the last two inputs (10 and 11) give output difference 1.
private theorem fiber_one_one :
    Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 1) = 1) = {2, 3} := by decide

private theorem toyBox_one_one : differentialTransitionProb toyBox 1 1 = 1 / 2 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [fiber_one_one, Finset.card_pair (by decide)]
  norm_num

private theorem toyBox_one_zero : differentialTransitionProb toyBox 1 0 = 1 / 2 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 1) = 0)).card = 2
    by decide]

-- The low-bit projection separates two nonzero rows: 01 always flips the output;
-- 10 never does. This catches a table that gives all nonzero inputs the same row.
private def lowBit (x : BitVec 2) : BitVec 1 := x.setWidth 1

example : differentialTransitionProb lowBit 1 1 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => lowBit x ^^^ lowBit (x ^^^ 1) = 1)).card = 4
    by decide]

example : differentialTransitionProb lowBit 2 1 = 0 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => lowBit x ^^^ lowBit (x ^^^ 2) = 1)).card = 0
    by decide]

example : ∑ b, differentialTransitionProb toyBox 1 b = 1 := by
  rw [show (Finset.univ : Finset (BitVec 1)) = {0, 1} by decide, Finset.sum_pair (by decide),
    toyBox_one_zero, toyBox_one_one]
  norm_num

example : Even (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 1) = 1)).card := by
  rw [fiber_one_one]
  exact ⟨1, by decide⟩

-- XOR-translation by 10 moves the fiber for output difference 1 from {10,11} to {00,01}.
private theorem fiber_one_one_translated :
    Finset.univ.filter (fun x => toyBox (x ^^^ 2) ^^^ toyBox ((x ^^^ 1) ^^^ 2) = 1) = {0, 1} := by
  decide

example : differentialTransitionProb (fun x => toyBox (x ^^^ 2)) 1 1 = 1 / 2 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [fiber_one_one_translated, Finset.card_pair (by decide)]
  norm_num

-- An empty output word is the only possible output difference. An empty input word supplies
-- one input, not zero; the zero row for a constant one-bit output is still concentrated at 0.
example : differentialTransitionProb (fun _ : BitVec 1 => 0#0) 1 0 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [show ((Finset.univ : Finset (BitVec 1)).filter (fun _ => 0#0 ^^^ 0#0 = 0)).card = 2
    by decide]
  norm_num

example : differentialTransitionProb (fun _ : BitVec 0 => 1#1) 0 0 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [show ((Finset.univ : Finset (BitVec 0)).filter (fun _ => 1#1 ^^^ 1#1 = 0)).card = 1
    by decide]
  norm_num

private def widths (i : Fin 3) : ℕ := if i = 0 then 2 else if i = 1 then 1 else 3

private def matching : (i : Fin 2) → BitVec (widths i.castSucc) × BitVec (widths i.succ) :=
  Fin.cases (1, 1) (Fin.cases (1, 5) (fun i => i.elim0))

private def mismatching : (i : Fin 2) → BitVec (widths i.castSucc) × BitVec (widths i.succ) :=
  Fin.cases (1, 1) (Fin.cases (0, 5) (fun i => i.elim0))

-- The shared one-bit boundary is 1 in both pairs, even though the endpoints differ in width.
example : IsDifferentialCharacteristic matching :=
  (isDifferentialCharacteristic_iff_adjacent _).2 (by decide)

example : ¬ IsDifferentialCharacteristic mismatching :=
  mt (isDifferentialCharacteristic_iff_adjacent _).1 (by decide)

example : IsDifferentialCharacteristic (w := fun _ => 2) (fun i : Fin 0 => i.elim0) :=
  isDifferentialCharacteristic_zero _

example : IsDifferentialCharacteristic (w := fun _ => 2) (fun _ : Fin 1 => (1, 3)) :=
  (isDifferentialCharacteristic_iff_adjacent _).2 (by decide)

private def rounds : (i : Fin 2) → BitVec (widths i.castSucc) → BitVec (widths i.succ) :=
  Fin.cases toyBox (Fin.cases (fun _ => 0) (fun i => i.elim0))

-- The second round is constant: it cannot realize its prescribed nonzero output difference.
-- This does not invalidate `matching`, a statement about compatibility, not realizability.
example : differentialTransitionProb (rounds 1) (matching 1).1 (matching 1).2 = 0 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  have h : (Finset.univ.filter (fun x =>
      rounds 1 x ^^^ rounds 1 (x ^^^ (matching 1).1) = (matching 1).2)).card = 0 := by decide
  rw [h]
  simp

-- A client uses translation invariance to read an entry from a translated table.
example : differentialTransitionProb (fun x => toyBox (x ^^^ 3)) 1 0 = 1 / 2 := by
  rw [differentialTransitionProb_xor_input, toyBox_one_zero]

private abbrev CoinPair := Fin 2 → Bool

private noncomputable abbrev coinLaw : Measure CoinPair := uniformOn Set.univ

private def heads (i : Fin 2) : Set CoinPair := {ω | ω i = true}

-- Of the four equally likely ordered pairs, just (heads, heads) meets both events.
example : coinLaw.real (⋂ i, heads i) = 1 / 4 := by
  have h : (⋂ i, heads i) = {fun _ : Fin 2 => true} := by
    ext ω
    simp [heads, funext_iff]
  rw [h, measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_pi_const]
  norm_num [ENNReal.toReal_div]

-- Use the product theorem on independent coordinates, with the marginals supplied by the
-- hand-enumerated nontrivial table entry above.
example : coinLaw.real (⋂ i, heads i) = 1 / 4 := by
  have hPi : coinLaw = Measure.pi (fun _ : Fin 2 => uniformOn (Set.univ : Set Bool)) := by
    simpa only [Set.pi_univ Set.univ] using
      (uniformOn_pi (ι := Fin 2) (f := fun _ => (Set.univ : Set Bool)))
  have hInd : iIndepSet heads coinLaw := by
    rw [hPi, iIndepSet_iff_meas_biInter (fun _ => MeasurableSet.of_discrete)]
    intro s
    have hEval : iIndepFun (fun (i : Fin 2) (ω : CoinPair) => ω i)
        (Measure.pi (fun _ : Fin 2 => uniformOn (Set.univ : Set Bool))) :=
      iIndepFun_pi (X := fun _ (b : Bool) => b) (fun _ => aemeasurable_id)
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hEval
      s (sets := fun _ => ({true} : Set Bool)) (fun _ _ => measurableSet_singleton _)
  have hMarginal (i : Fin 2) : coinLaw.real (heads i) = (1 / 2 : ℝ) := by
    have hi := measurePreserving_eval (fun _ : Fin 2 => uniformOn (Set.univ : Set Bool)) i
    rw [measureReal_def, hPi, show heads i = Function.eval i ⁻¹' ({true} : Set Bool) from rfl,
      hi.measure_preimage (measurableSet_singleton true).nullMeasurableSet, uniformOn_univ,
      Measure.count_singleton]
    norm_num [ENNReal.toReal_div]
  have h := measureReal_iInter_eq_prod_differentialTransitionProb
    (fun _ : Fin 2 => toyBox) (fun _ => 1) (fun _ => 1) hInd
    (fun i => by rw [toyBox_one_one]; norm_num [hMarginal i])
  rw [h, toyBox_one_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

end Cslib.Crypto.SymmetricKey
