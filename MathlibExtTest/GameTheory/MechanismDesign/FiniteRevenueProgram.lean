/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram

private abbrev Types := fun _ : Unit ↦ Bool
private def high : Unit → Bool := fun _ ↦ true
private def low : Unit → Bool := fun _ ↦ false

private noncomputable def value : ∀ i : Unit, Types i → Bool → ℝ :=
  fun _ t a ↦ if t && a then 2 else 0

/-- The high report buys a half chance of receiving the item for 1; the low report gets nothing
and pays `fee`, which is 0 in the feasible exercise and nonzero in the falsifying tests. -/
private noncomputable def raffle (fee : ℝ) : Point Types Bool := fun (b, c) ↦
  match c with
  | .inl a => if b () then 1 / 2 else if a then 0 else 1
  | .inr _ => if b () then 1 else fee

private theorem raffle_simplex (fee : ℝ) : SimplexFeasible (raffle fee) := by
  intro b
  constructor
  · intro a
    cases hb : b () <;> cases a <;> norm_num [probability, raffle, hb]
  · cases hb : b () <;> norm_num [massRow, LinearMap.sum_apply, Fintype.sum_bool,
      probability, raffle, hb]

private theorem raffle_exPost : ExPostFeasible value (raffle 0) := by
  refine ⟨raffle_simplex 0, ?_, ?_⟩
  · intro i b r
    cases i
    cases hb : b () <;> cases r <;>
      norm_num [dsicRow, utilityRow_apply, Fintype.sum_bool, value, probability, payment,
        raffle, hb]
  · intro i b
    cases i
    cases hb : b () <;>
      norm_num [exPostIRRow, utilityRow_apply, Fintype.sum_bool, value, probability, payment,
        raffle, hb]

private noncomputable def highPrior (b : Unit → Bool) : ℝ :=
  if b = high then 1 else 0

private theorem highPrior_nonneg (b : Unit → Bool) : 0 ≤ highPrior b := by
  unfold highPrior
  split <;> norm_num

private theorem highPrior_total : ∑ b, highPrior b = 1 := by
  simp [highPrior]

/-- Exercise: reconstruct the lottery and measure truthful revenue, checking both columns. -/
example :
    let m := toMechanism (raffle 0) raffle_exPost.1
    (m high).1.weights true = 1 / 2 ∧
      (m high).1.weights false = 1 / 2 ∧
      IsDominantStrategyIncentiveCompatible (utility value) m ∧
      IsExPostIR value m ∧ expectedRevenue highPrior m = 1 := by
  dsimp only
  have h := (exPostFeasible_ofMechanism_iff value (toMechanism (raffle 0) raffle_exPost.1)).mp
    (by simpa using raffle_exPost)
  refine ⟨?_, ?_, h.1, h.2, ?_⟩
  · norm_num [probability, raffle, high]
  · norm_num [probability, raffle, high]
  · rw [expectedRevenue_toMechanism]
    norm_num [revenueRow, LinearMap.sum_apply, smul_eq_mul, payment, highPrior, raffle, high]

example : BayesFeasible value highPrior (raffle 0) :=
  bayesFeasible_of_exPostFeasible value highPrior highPrior_nonneg highPrior_total raffle_exPost

private theorem interim_highPrior (t : Bool) (m : Mechanism Types Bool) :
    interimUtility highPrior (fun i b ↦ utility value i (b i)) () t m =
      if true = t then utility value () true (m high) else 0 := by
  simp [interimUtility, highPrior, ite_mul, high]

/-- Charging 2 at the null low type passes the interim rows but fails the pointwise program. -/
example : BayesFeasible value highPrior (raffle 2) ∧ ¬ ExPostFeasible value (raffle 2) := by
  let m := toMechanism (raffle 2) (raffle_simplex 2)
  have hB : BayesFeasible value highPrior (ofMechanism m) := by
    apply (bayesFeasible_ofMechanism_iff value highPrior highPrior_nonneg highPrior_total m).mpr
    constructor
    · intro i t r
      cases i
      rw [interim_highPrior, interim_highPrior]
      cases t <;> cases r <;>
        norm_num [m, utility, Taxation.quasilinearUtility, expectedValue, Fintype.sum_bool,
          raffle, high, probability, payment, value]
    · intro i t
      cases i
      rw [interim_highPrior]
      cases t <;>
        norm_num [m, utility, Taxation.quasilinearUtility, expectedValue, Fintype.sum_bool,
          raffle, high, probability, payment, value]
  refine ⟨by simpa [m] using hB, fun hE ↦ ?_⟩
  have hIR := hE.2.2 () low
  norm_num [exPostIRRow, utilityRow_apply, Fintype.sum_bool, value, low, probability, payment,
    raffle] at hIR

/-- The high type's interim deviation row toward the low report is minus the low report's fee:
truthful utility is 0, and reporting low gives utility minus the fee. -/
private theorem bicRow_raffle (fee : ℝ) :
    bicRow value highPrior () true false (raffle fee) = -fee := by
  simp [bicRow, sliceUtilityRow, highPrior, high, utilityRow_apply, value, probability, payment,
    raffle]

private theorem interimIRRow_raffle (fee : ℝ) :
    interimIRRow value highPrior () true (raffle fee) = 0 := by
  simp [interimIRRow, sliceUtilityRow, highPrior, high, utilityRow_apply, value, probability,
    payment, raffle]

/-- Boundary: with no fee the high type is exactly indifferent to misreporting. -/
example : bicRow value highPrior () true false (raffle 0) = 0 := by
  simp [bicRow_raffle]

/-- Paying low reports 1/2 makes misreporting strictly profitable for the high type, the only
type with positive mass. Its interim IR row holds with equality, and the BIC row shows that
the point is not Bayes-feasible. -/
example : 0 < bicRow value highPrior () true false (raffle (-1 / 2)) ∧
    interimIRRow value highPrior () true (raffle (-1 / 2)) = 0 ∧
    ¬ BayesFeasible value highPrior (raffle (-1 / 2)) := by
  refine ⟨by norm_num [bicRow_raffle], interimIRRow_raffle _, fun h ↦ ?_⟩
  have hB := h.2.1 () true false
  norm_num [bicRow_raffle] at hB

/-- A null type's interim IC and IR rows are identically zero. -/
example : bicRow value highPrior () false true = 0 ∧ interimIRRow value highPrior () false = 0 := by
  apply bayesRows_eq_zero_of_sliceMass_eq_zero value highPrior highPrior_nonneg
  simp [sliceMass, highPrior, high]

/-- One item, two bidders, one type each. Each proposed interim winning probability is 1.
With one profile those are the corresponding ex-post probabilities, which cannot be coupled. -/
example : ¬ ∃ (m : Mechanism (fun _ : Fin 2 ↦ Unit) (Option (Fin 2))),
    ∀ i : Fin 2, (m (fun _ ↦ ())).1.weights (some i) = 1 := by
  rintro ⟨m, h⟩
  let q := (m (fun _ ↦ ())).1
  have htotal := q.total_of_fintype
  have h0 : q.weights (some 0) = 1 := h 0
  have h1 : q.weights (some 1) = 1 := h 1
  rw [Fintype.sum_option, Fin.sum_univ_two, h0, h1] at htotal
  linarith [q.weights_nonneg none]

private abbrev TwoTypes := fun _ : Fin 2 ↦ Bool
private def diagonal (t : Bool) : Fin 2 → Bool := fun _ ↦ t
private def offDiagonal : Fin 2 → Bool := fun i ↦ i = 0

private noncomputable def diagonalPrior (b : Fin 2 → Bool) : ℝ :=
  (if b = diagonal false then 1 / 2 else 0) + (if b = diagonal true then 1 / 2 else 0)

private theorem diagonalPrior_nonneg (b : Fin 2 → Bool) : 0 ≤ diagonalPrior b := by
  unfold diagonalPrior
  split <;> split <;> norm_num

private theorem diagonalPrior_total : ∑ b, diagonalPrior b = 1 := by
  norm_num [diagonalPrior, Finset.sum_add_distrib]

private theorem sliceMass_diagonal : sliceMass diagonalPrior (0 : Fin 2) true = 1 / 2 := by
  norm_num [sliceMass, diagonalPrior, Finset.sum_add_distrib, diagonal]

/-- Under this joint prior, a true type of `true` for bidder 0 fixes bidder 1's type at `true`. -/
example : conditionalWeight diagonalPrior (0 : Fin 2) true (diagonal true) = 1 ∧
    conditionalWeight diagonalPrior (0 : Fin 2) true offDiagonal = 0 := by
  have hne : diagonal true ≠ diagonal false := by
    intro h
    have := congrFun h 0
    simp [diagonal] at this
  have hn₀ : offDiagonal ≠ diagonal false := by
    intro h
    have := congrFun h 0
    simp [offDiagonal, diagonal] at this
  have hn₁ : offDiagonal ≠ diagonal true := by
    intro h
    have := congrFun h 1
    simp [offDiagonal, diagonal] at this
  norm_num [conditionalWeight, sliceMass_diagonal, diagonalPrior, hne, hn₀, hn₁,
    diagonal, offDiagonal]

private noncomputable def matchFee : Mechanism TwoTypes Unit :=
  fun b ↦ (Convexity.StdSimplex.single (), fun _ ↦ if b 0 = b 1 then 0 else 1)

private def zeroValue : ∀ i : Fin 2, TwoTypes i → Unit → ℝ := fun _ _ _ ↦ 0

/-- A pointwise participation failure off the diagonal does not affect interim IR or BIC
under a joint prior concentrated on the diagonal. -/
example : BayesFeasible zeroValue diagonalPrior (ofMechanism matchFee) ∧
    ¬ ExPostFeasible zeroValue (ofMechanism matchFee) := by
  have hval (i : Fin 2) (t : Bool) (b : Fin 2 → Bool) :
      utility zeroValue i t (matchFee b) ≤ 0 := by
    simp [utility, Taxation.quasilinearUtility, expectedValue, zeroValue, matchFee]
    split <;> norm_num
  have htruth (i : Fin 2) (b : Fin 2 → Bool) :
      diagonalPrior b * utility zeroValue i (b i) (matchFee b) = 0 := by
    by_cases h : b 0 = b 1
    · simp [utility, Taxation.quasilinearUtility, expectedValue, zeroValue, matchFee, h]
    · have hn (t : Bool) : b ≠ diagonal t := by
        rintro rfl
        exact h rfl
      simp [diagonalPrior, hn]
  constructor
  · apply (bayesFeasible_ofMechanism_iff zeroValue diagonalPrior
      diagonalPrior_nonneg diagonalPrior_total matchFee).mpr
    constructor
    · intro i t r
      unfold interimUtility
      apply Finset.sum_le_sum
      intro b _
      rw [htruth]
      simpa only [mul_zero] using mul_le_mul_of_nonneg_left
        (hval i (b i) (Function.update b i r)) (diagonalPrior_nonneg b)
    · intro i t
      simp [interimUtility, htruth]
  · intro h
    have hIR := (exPostFeasible_ofMechanism_iff zeroValue matchFee).mp h |>.2 0 offDiagonal
    norm_num [utility, Taxation.quasilinearUtility, expectedValue, zeroValue, matchFee,
      offDiagonal] at hIR
