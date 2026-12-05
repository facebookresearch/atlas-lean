/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JointTransfers
import Mathlib.Tactic.NormNum
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Joint-draw tests

Two distinct prizes can induce the same allocation but different bills. The three draw
probabilities are one quarter, one quarter and one half. The second outcome has value nine,
the first has value one; the three charges are minus one, three and two.
-/

open Convexity MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

namespace MathlibExtTest.GameTheory.MechanismDesign.JointTransfers

private def outcome (d : Fin 3) : Bool := d == 2
private noncomputable def bills (d : Fin 3) (_ : Unit) : ℝ :=
  if d = 0 then -1 else if d = 1 then 3 else 2
private noncomputable def law : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights (fun d => if d = 2 then 1 / 2 else 1 / 4)
    (fun d => by split <;> norm_num) (by norm_num [Fin.sum_univ_succ])
private noncomputable def value : ∀ _ : Unit, Unit → Bool → ℝ :=
  fun _ _ o => if o then 9 else 1

example : (compress law outcome bills).2 () = 3 / 2 := by
  norm_num [compress, bills, law, Fin.sum_univ_succ]

example : payoff value () () (compress law outcome bills) = 7 / 2 := by
  rw [payoff_compress]
  norm_num [law, outcome, bills, value, Fin.sum_univ_succ]

/-- The second draw gives the same outcome as the first, yet realized surplus is negative.
Positive utility at the compressed contract is not a guarantee after every realization. -/
example : outcome 0 = outcome 1 ∧ value () () (outcome 1) - bills 1 () < 0 := by
  norm_num [outcome, bills, value]


private abbrev BitRule := (Unit → Bool) → Bool
private def same : BitRule := fun r => r ()
private def opposite : BitRule := fun r => !(r ())
private theorem diff : same ≠ opposite := by
  intro e
  have := congrFun e (fun _ => false)
  simp [same, opposite] at this

private noncomputable def coin : MathlibExt.GameTheory.MechanismDesign.RandomizedMechanism
    (fun _ : Unit => Bool) Bool := by
  classical
  refine PMF.ofFinset (fun f => if f ∈ ({same, opposite} : Finset BitRule) then 2⁻¹ else 0)
    {same, opposite} ?_ (fun f hf => ite_eq_right hf)
  rw [Finset.sum_insert (by simpa using diff), Finset.sum_singleton]
  simp [ENNReal.inv_two_add_inv_two]

private noncomputable def matchValue (_ : Unit) (s o : Bool) : ℝ := if s = o then 1 else 0

private theorem expectedHalf (s : Bool) (r : Unit → Bool) :
    coin.HasExpectedUtility matchValue () s r (1 / 2) := by
  classical
  unfold MathlibExt.GameTheory.MechanismDesign.RandomizedMechanism.HasExpectedUtility
  convert hasSum_fintype (fun f : BitRule => (coin f).toReal * matchValue () s (f r)) using 1
  rw [← Finset.sum_subset (Finset.subset_univ ({same, opposite} : Finset BitRule))]
  · rw [Finset.sum_insert (by simpa using diff), Finset.sum_singleton]
    cases s <;> cases hr : r () <;>
      norm_num [coin, matchValue, same, opposite, hr, ENNReal.toReal_inv]
  · intro f _ hf
    have hne : ¬ (f = same ∨ f = opposite) := by simpa using hf
    simp [coin, hne]

/-- A fair choice between the truthful bit-rule and its opposite completely erases the report
in distribution. No type gains by lying, but one positively weighted rule is not truthful. -/
example :
    MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
      (payoff matchValue) (marginals coin) ∧ ¬ coin.IsUniversallyTruthful matchValue := by
  constructor
  · apply (dsic_marginals_iff _ _).2
    exact fun _ r a => ⟨1/2, 1/2, expectedHalf _ _, expectedHalf _ _, le_rfl⟩
  · intro h
    have hs : opposite ∈ coin.support := by simp [coin]
    have bad := h opposite hs () (fun _ => false) true
    norm_num [matchValue, opposite] at bad

end MathlibExtTest.GameTheory.MechanismDesign.JointTransfers
