/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.DifferenceLemma

/-!
# Tests for the bridge from games to events

* Games and events: a game that tests membership in an event `S` succeeds with the probability
  of `S`.
* The event forms of the difference lemma are generic probability; their tests are in
  `MathlibExtTest.Probability.ProbabilityMassFunction.DifferenceLemma`.
-/

@[expose] public section

namespace Cslib.Crypto.FrameworkTests.DifferenceLemma

open Cslib.Crypto.Framework

/-- Four equally likely outcomes. -/
noncomputable def unif4 : PMF (Fin 4) := Cslib.Probability.PMF.uniformOfFintype (Fin 4)

/-- Under `unif4`, an event given by a finite set has probability its size over `4`. -/
theorem toReal_toOuterMeasure_unif4 (s : Finset (Fin 4)) :
    (unif4.toOuterMeasure (s : Set (Fin 4))).toReal = s.card / 4 := by
  rw [PMF.toOuterMeasure_apply_finset]
  simp only [unif4, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_ofNat, div_eq_mul_inv]

/-- The game that tests for the outcome `1` succeeds with the probability of the event on which
it outputs `1`. -/
example : winProb (unif4.map fun ω => decide (ω = 1)) =
    (unif4.toOuterMeasure {ω | decide (ω = 1) = true}).toReal :=
  winProb_map_eq_toReal_toOuterMeasure unif4 _

/-- That game succeeds with probability `1/4`. -/
example : winProb (unif4.map fun ω => decide (ω = 1)) = 1 / 4 := by
  rw [winProb_map_eq_toReal_toOuterMeasure]
  have hset : {ω : Fin 4 | decide (ω = 1) = true} = ↑({1} : Finset (Fin 4)) := by
    ext ω
    simp
  rw [hset, toReal_toOuterMeasure_unif4,
    show (({1} : Finset (Fin 4)).card = 1) from by decide]
  norm_num

/-- The membership game for `{1}` succeeds with the probability of `{1}`. -/
example : winProb (unif4.map fun ω => decide (ω ∈ ({1} : Set (Fin 4)))) =
    (unif4.toOuterMeasure {1}).toReal := by
  classical
  exact winProb_map_decide_mem unif4 _

#print axioms winProb_map_eq_toReal_toOuterMeasure
#print axioms winProb_map_decide_mem

end Cslib.Crypto.FrameworkTests.DifferenceLemma
