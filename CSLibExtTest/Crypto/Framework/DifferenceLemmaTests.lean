/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.DifferenceLemma

/-!
# Tests for the difference lemma for events

* Games and events: a game that tests membership in an event `S` succeeds with the probability
  of `S`.
* Four equally likely outcomes with `W₀ = {0, 1}`, `W₁ = {0}` and `Z = {1}`: the lemma applies
  and its bound `1/4` is attained.
* Without `W₀ \ Z = W₁ \ Z` the bound fails: `{0}` and `∅` differ by `1/4`, while `Z = ∅`.
* A null bad event: the two events have the same probability.
* Two experiments on four equally likely coins, the first outputting the coin and the second
  outputting `0` on the coin `3`: they agree outside `{3}`, the lemma applies, and for the event
  `{3}` its bound `1/4` is attained; with the empty bad event the bound fails.
* Identical experiments: the empty bad event suffices.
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

/-- A game that tests membership in an event `S` succeeds with the probability of `S`. -/
theorem winProb_map_decide_mem {Ω : Type*} (μ : PMF Ω) (S : Set Ω) [DecidablePred (· ∈ S)] :
    winProb (μ.map fun ω => decide (ω ∈ S)) = (μ.toOuterMeasure S).toReal := by
  rw [winProb_map_eq_toReal_toOuterMeasure]
  have hS : {ω : Ω | decide (ω ∈ S) = true} = S := by
    ext ω
    simp
  simp only [hS]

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

/-- The difference lemma applies to `W₀ = {0, 1}`, `W₁ = {0}` and `Z = {1}`, since
`{0, 1} \ {1} = {0} \ {1}`. -/
example : |(unif4.toOuterMeasure {0, 1}).toReal - (unif4.toOuterMeasure {0}).toReal| ≤
    (unif4.toOuterMeasure {1}).toReal :=
  abs_toOuterMeasure_sub_le_of_sdiff_eq unif4 (by ext x; fin_cases x <;> simp)

/-- There the bound is attained: both sides are `1/4`. -/
example : |(unif4.toOuterMeasure {0, 1}).toReal - (unif4.toOuterMeasure {0}).toReal| = 1 / 4 ∧
    (unif4.toOuterMeasure {1}).toReal = 1 / 4 := by
  simp only [← Finset.coe_insert, ← Finset.coe_singleton, toReal_toOuterMeasure_unif4,
    show (({0, 1} : Finset (Fin 4)).card = 2) from by decide,
    show (({0} : Finset (Fin 4)).card = 1) from by decide,
    show (({1} : Finset (Fin 4)).card = 1) from by decide]
  norm_num

/-- Without `W₀ \ Z = W₁ \ Z` the bound fails: `{0}` and `∅` differ by `1/4`, while `Z = ∅`. -/
example : ¬ |(unif4.toOuterMeasure {0}).toReal - (unif4.toOuterMeasure ∅).toReal| ≤
    (unif4.toOuterMeasure ∅).toReal := by
  simp only [← Finset.coe_singleton, ← Finset.coe_empty, toReal_toOuterMeasure_unif4,
    Finset.card_empty, show (({0} : Finset (Fin 4)).card = 1) from by decide]
  norm_num

/-- A null bad event: if `Pr[Z] = 0` and `W₀ \ Z = W₁ \ Z`, then `Pr[W₀] = Pr[W₁]`. -/
example {Ω : Type*} (μ : PMF Ω) {W₀ W₁ Z : Set Ω} (h : W₀ \ Z = W₁ \ Z)
    (hZ : μ.toOuterMeasure Z = 0) :
    (μ.toOuterMeasure W₀).toReal = (μ.toOuterMeasure W₁).toReal := by
  have hle := abs_toOuterMeasure_sub_le_of_sdiff_eq μ h
  rw [hZ, ENNReal.toReal_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- The first experiment outputs the coin. -/
def out₀ (ω : Fin 4) : Fin 4 := ω

/-- The second experiment outputs the coin, except `0` on the coin `3`. -/
def out₁ (ω : Fin 4) : Fin 4 := if ω = 3 then 0 else ω

/-- The first experiment outputs `3` with probability `1/4`. -/
private theorem toReal_map_out₀_singleton3 :
    ((unif4.map out₀).toOuterMeasure {3}).toReal = 1 / 4 := by
  have hid : out₀ = id := rfl
  rw [hid, PMF.map_id, ← Finset.coe_singleton, toReal_toOuterMeasure_unif4,
    show (({3} : Finset (Fin 4)).card = 1) from by decide]
  norm_num

/-- The second experiment never outputs `3`. -/
private theorem toReal_map_out₁_singleton3 :
    ((unif4.map out₁).toOuterMeasure {3}).toReal = 0 := by
  rw [PMF.toOuterMeasure_apply_singleton, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
  have e0 : (3 : Fin 4) ≠ out₁ 0 := by decide
  have e1 : (3 : Fin 4) ≠ out₁ 1 := by decide
  have e2 : (3 : Fin 4) ≠ out₁ 2 := by decide
  have e3 : (3 : Fin 4) ≠ out₁ 3 := by decide
  simp [e0, e1, e2, e3]

/-- The two experiments agree outside the bad event `{3}`, so the difference lemma applies to
every event of outcomes. -/
example (E : Set (Fin 4)) :
    |((unif4.map out₀).toOuterMeasure E).toReal - ((unif4.map out₁).toOuterMeasure E).toReal| ≤
      (unif4.toOuterMeasure {3}).toReal :=
  abs_toOuterMeasure_map_sub_le_of_eqOn_compl unif4 (fun ω hω => by simp_all [out₀, out₁]) E

/-- For the event `{3}` the bound `1/4` is attained: the first experiment outputs `3` with
probability `1/4`, the second never does. -/
example : ((unif4.map out₀).toOuterMeasure {3}).toReal = 1 / 4 ∧
    ((unif4.map out₁).toOuterMeasure {3}).toReal = 0 ∧
    (unif4.toOuterMeasure {3}).toReal = 1 / 4 := by
  have h3 : (unif4.toOuterMeasure ({3} : Set (Fin 4))).toReal = 1 / 4 := by
    rw [← Finset.coe_singleton, toReal_toOuterMeasure_unif4,
      show (({3} : Finset (Fin 4)).card = 1) from by decide]
    norm_num
  exact ⟨toReal_map_out₀_singleton3, toReal_map_out₁_singleton3, h3⟩

/-- With the empty bad event the bound fails: the experiments differ on the coin `3`. -/
example : ¬ |((unif4.map out₀).toOuterMeasure {3}).toReal -
    ((unif4.map out₁).toOuterMeasure {3}).toReal| ≤ (unif4.toOuterMeasure ∅).toReal := by
  have hempty : (unif4.toOuterMeasure (∅ : Set (Fin 4))).toReal = 0 := by
    rw [← Finset.coe_empty, toReal_toOuterMeasure_unif4, Finset.card_empty]
    norm_num
  rw [toReal_map_out₀_singleton3, toReal_map_out₁_singleton3, hempty]
  norm_num

/-- Identical experiments: the empty bad event suffices, so every event has the same probability
in both. -/
example {Ω α : Type*} (μ : PMF Ω) (X : Ω → α) (E : Set α) :
    |((μ.map X).toOuterMeasure E).toReal - ((μ.map X).toOuterMeasure E).toReal| ≤
      (μ.toOuterMeasure ∅).toReal :=
  abs_toOuterMeasure_map_sub_le_of_eqOn_compl μ (fun _ _ => rfl) E

#print axioms winProb_map_eq_toReal_toOuterMeasure
#print axioms abs_toOuterMeasure_sub_le_of_sdiff_eq
#print axioms abs_toOuterMeasure_map_sub_le_of_eqOn_compl

end Cslib.Crypto.FrameworkTests.DifferenceLemma
