/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP
meta import MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the single-buyer revenue program

A three-type instance (values `1`, `2`, `4`, equally likely) checks that the compiler is not
specialized to two types: both posted prices `2` and `4` earn `4 / 3`, and the same dual
certifies both. The tests also exercise signed charges, the noncanonical charge split, and
rejection of a manipulable primal.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleBuyerLP

open MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

/-! ### Dimensions -/

example : numCols 3 = 9 := rfl
example : numRows 3 = 15 := rfl

/-! ### A three-type instance -/

/-- Values `1`, `2`, `4`. -/
def values3 : Fin 3 → ℚ := ![1, 2, 4]

/-- Equally likely types. -/
def prior3 : Fin 3 → ℚ := ![1 / 3, 1 / 3, 1 / 3]

/-- Posted price `4`. -/
def priceFour : Fin (numCols 3) → ℚ := encodeQ ![0, 0, 1] ![0, 0, 4]

/-- Posted price `2`. -/
def priceTwo : Fin (numCols 3) → ℚ := encodeQ ![0, 1, 1] ![0, 2, 2]

/-- Posted price `1`. -/
def priceOne : Fin (numCols 3) → ℚ := encodeQ ![1, 1, 1] ![1, 1, 1]

/-- Weights `1` on the lowest participation row, `2 / 3` and `1 / 3` on the adjacent
downward incentive rows, `4 / 3` on the top allocation bound. -/
def dual3 : Fin (numRows 3) → ℚ :=
  dualQ ![0, 0, 4 / 3] ![1, 0, 0] ![![0, 0, 0], ![2 / 3, 0, 0], ![0, 1 / 3, 0]]

#guard checks values3 prior3 priceFour dual3 0
#guard checks values3 prior3 priceTwo dual3 0
#guard !checks values3 prior3 priceOne dual3 0
#guard checks values3 prior3 priceOne dual3 (1 / 3)

theorem priceFour_accepted : checks values3 prior3 priceFour dual3 0 = true := by
  decide +kernel

theorem priceTwo_accepted : checks values3 prior3 priceTwo dual3 0 = true := by
  decide +kernel

theorem priceOne_rejected : checks values3 prior3 priceOne dual3 0 = false := by
  decide +kernel

/-- The certificate bounds every real competitor of the three-type instance by `4 / 3`. -/
example (M : Mechanism 3) (hM : M.Feasible)
    (hir : M.IndividuallyRational (fun i => (values3 i : ℝ)))
    (hic : M.IncentiveCompatible (fun i => (values3 i : ℝ))) :
    M.revenue (fun i => (prior3 i : ℝ)) ≤ 4 / 3 := by
  obtain ⟨-, -, -, -, hopt⟩ := optimal_of_checks _ _ _ _ priceFour_accepted
  have h := hopt M hM hir hic
  rw [priceFour, decode_cast_encodeQ] at h
  simp only [Mechanism.revenue, Fin.sum_univ_three, ofRat, prior3] at h ⊢
  norm_num at h ⊢
  linarith

/-- The decoded accepted primal is the posted price `4`. -/
example : decode (fun c => (priceFour c : ℝ)) = ofRat ![0, 0, 1] ![0, 0, 4] :=
  decode_cast_encodeQ _ _

/-! ### Signed charges -/

/-- A mechanism that pays the low type `1` and charges the high type `2`. -/
noncomputable def subsidy : Mechanism 2 where
  alloc := ![0, 1]
  charge := ![-1, 2]

/-- The encoding records the subsidy in the negative charge part and decodes back. -/
example : decode (encode subsidy) = subsidy := decode_encode subsidy

example : encode subsidy (colEquiv 2 (2, 0)) = 1 ∧ encode subsidy (colEquiv 2 (1, 0)) = 0 := by
  simp [encode, subsidy]

/-- Two different nonnegative splits of the same charge decode to the same mechanism. -/
example (z : Fin (numCols 1) → ℝ) (hz : z (colEquiv 1 (1, 0)) = 3)
    (hz' : z (colEquiv 1 (2, 0)) = 1) (w : Fin (numCols 1) → ℝ)
    (hw : w (colEquiv 1 (1, 0)) = 2) (hw' : w (colEquiv 1 (2, 0)) = 0) :
    (decode z).charge 0 = (decode w).charge 0 := by
  simp only [decode, hz, hz', hw, hw']
  norm_num

/-! ### Rejection of a manipulable primal -/

/-- Charging each of the three types its value is rejected with every dual and budget. -/
example (y : Fin (numRows 3) → ℚ) (ε : ℚ) :
    checks values3 prior3 (encodeQ ![1, 1, 1] ![1, 2, 4]) y ε = false := by
  refine checks_eq_false_of_not_incentiveCompatible _ _ _ ?_ y ε
  rw [decode_cast_encodeQ]
  intro h
  have := h 2 0
  simp [Mechanism.utility, ofRat, values3] at this

end MathlibExtTest.GameTheory.MechanismDesign.SingleBuyerLP
