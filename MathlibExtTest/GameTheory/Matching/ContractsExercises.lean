/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Choice
public import Mathlib.Data.Fin.VecNotation

/-! # Weeks 11 and 12: worked examples and exercises for matching with contracts

The finite examples use menu tables and explicit offer histories. Exercises 11.2, 11.3(a) and
12.2 apply general theorems, not finite enumeration. In the examples, numbering starts at `0`.

* Week 11 examples: unit-demand substitution, complements, responsive top-`q`, and two rival
  contracts of one doctor.
* 11.1: the full table of a unit-demand choice and its three conditions.
* 11.2: substitutes is equivalent to monotone rejection, and substitutes with the law of
  aggregate demand implies IRC (the general theorems of `Contracts.Choice`).
* 11.3: (a) top-`q` for a ranking without repetitions; (b) a substitutable choice satisfying
  neither IRC nor the law of aggregate demand.
* Week 12 worked example: the four-contract market. Its unique stable allocation, the iteration
  of the operator `step` actually used by the library, and, separately, the printed sequential
  cumulative-offer orders (12.1), which are illustrations and not `step`.
* Failure without IRC: a fixed point whose intersection is blocked.
* 12.2: `step` is monotone under substitutes (`Market.stepHom`).
* 12.3: classification of every allocation in the substitutable market without the law of
  aggregate demand.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.Matching.ContractsExercises

open MathlibExt.GameTheory.Matching.Contracts Market Finset OrderDual

/-! ### Week 11 -/

/-- Unit demand with `a = 0` ranked above `b = 1`. -/
def unitDemand : ChoiceFn (Fin 2) := ChoiceFn.ofRanked [{0}, {1}]

/-- Exercise 11.1: the table of choices and rejections on the four menus. -/
theorem ex11_1_table :
    unitDemand.choose ∅ = ∅ ∧ unitDemand.reject ∅ = ∅ ∧
      unitDemand.choose {0} = {0} ∧ unitDemand.reject {0} = ∅ ∧
      unitDemand.choose {1} = {1} ∧ unitDemand.reject {1} = ∅ ∧
      unitDemand.choose {0, 1} = {0} ∧ unitDemand.reject {0, 1} = {1} := by
  decide +kernel

/-- Exercise 11.1: substitutes, IRC and the law of aggregate demand hold. -/
theorem ex11_1_conditions :
    unitDemand.Substitutes ∧ unitDemand.IRC ∧ unitDemand.LawOfAggregateDemand := by
  unfold ChoiceFn.Substitutes ChoiceFn.IRC ChoiceFn.LawOfAggregateDemand
  decide +kernel

/-- Unit-demand substitution: the chosen set is not monotone, but rejection is. -/
theorem unitDemand_switch :
    ¬ unitDemand.choose {1} ⊆ unitDemand.choose {0, 1} ∧
      unitDemand.reject {1} ⊆ unitDemand.reject {0, 1} := by
  decide +kernel

/-- Complements: `a` and `b` only together. -/
def complements : ChoiceFn (Fin 2) := ChoiceFn.ofRanked [{0, 1}]

theorem complements_table :
    complements.choose {0, 1} = {0, 1} ∧ complements.choose {0} = ∅ ∧
      complements.choose {1} = ∅ := by
  decide +kernel

theorem complements_not_substitutes : ¬ complements.Substitutes := by
  unfold ChoiceFn.Substitutes
  decide +kernel

/-- Exercise 11.2, both parts, for any contractive choice function. -/
example {X : Type} [DecidableEq X] (C : ChoiceFn X) :
    (C.Substitutes ↔ ∀ S T, S ⊆ T → C.reject S ⊆ C.reject T) ∧
      (C.Substitutes → C.LawOfAggregateDemand → C.IRC) :=
  ⟨ChoiceFn.substitutes_iff_reject_mono, ChoiceFn.irc_of_substitutes_of_lad⟩

/-- Exercise 11.3(a): for a ranking without repetitions, top-`q` satisfies substitutes, IRC
and aggregate demand. With quota zero it chooses nothing. -/
example {X : Type} [DecidableEq X] (r : List X) (hr : r.Nodup) (q : ℕ) :
    (ChoiceFn.topQ r q).Substitutes ∧ (ChoiceFn.topQ r q).IRC ∧
      (ChoiceFn.topQ r q).LawOfAggregateDemand ∧ ∀ S, (ChoiceFn.topQ r 0).choose S = ∅ :=
  ⟨ChoiceFn.topQ_substitutes r q, ChoiceFn.topQ_irc hr q, ChoiceFn.topQ_lad hr q,
    ChoiceFn.topQ_zero r⟩

/-- Rival contracts: `0` and `1` are two contracts of doctor `0`, `2` is doctor `1`'s. Top-two by
contract chooses both contracts of doctor `0`. -/
def rivalDoctor : Fin 3 → Fin 2 := ![0, 0, 1]

theorem rival_contracts :
    (ChoiceFn.topQ ([0, 1, 2] : List (Fin 3)) 2).choose univ = {0, 1} ∧
      rivalDoctor 0 = rivalDoctor 1 := by
  decide +kernel

/-- Exercise 11.3(b): `C({a}) = {a}`, `C({b}) = {b}`, `C({a, b}) = ∅`. -/
def noIRC : ChoiceFn (Fin 2) where
  choose S := if S = {0, 1} then ∅ else S
  choose_subset S := by
    split
    · exact empty_subset _
    · exact subset_rfl

theorem ex11_3b_table :
    noIRC.choose ∅ = ∅ ∧ noIRC.choose {0} = {0} ∧ noIRC.choose {1} = {1} ∧
      noIRC.choose {0, 1} = ∅ := by
  decide +kernel

theorem ex11_3b : noIRC.Substitutes ∧ ¬ noIRC.IRC ∧ ¬ noIRC.LawOfAggregateDemand := by
  unfold ChoiceFn.Substitutes ChoiceFn.IRC ChoiceFn.LawOfAggregateDemand
  decide +kernel

/-! ### Week 12: the four-contract worked example -/

/-- Contracts `0 = x₁` (`d₁`, `h₁`, low terms), `1 = x₁'` (`d₁`, `h₁`, high terms), `2 = x₂`
(`d₂`, `h₁`), `3 = y₂` (`d₂`, `h₂`). `d₁ : x₁' ≻ x₁`, `d₂ : x₂ ≻ y₂`; `h₁` has unit demand with
`x₁ ≻ x₂ ≻ x₁'`, and `h₂` accepts `y₂`. -/
def fourContract : Market (Fin 2) (Fin 2) (Fin 4) :=
  Market.ofRanked ![0, 0, 1, 1] ![0, 0, 0, 1]
    (fun d => if d = 0 then [1, 0] else [2, 3]) (by decide)
    (fun h => if h = 0 then [{0}, {2}, {1}] else [{3}]) (by decide) (by decide)

theorem fourContract_substitutes : fourContract.Substitutes := by
  have hL : ∀ h : Fin 2, ∀ A ∈ (if h = 0 then [{0}, {2}, {1}] else [{3}] :
      List (Finset (Fin 4))), A.card ≤ 1 := by decide
  exact fun h _ _ hST => rankedChoice_substitutes (hL h) hST

/-- `{x₁, y₂}` is the unique stable allocation. -/
theorem fourContract_isStable_iff (Y : Finset (Fin 4)) :
    fourContract.IsStable Y ↔ Y = {0, 3} := by
  revert Y
  decide +kernel

/-- `d₁` signs `x₁`, the contract it ranks second, not its favorite `x₁'` with the same
hospital. -/
theorem fourContract_second_choice :
    fourContract.dpref 0 = [1, 0] ∧ fourContract.doctorChoice 0 {0, 3} = some 0 := by
  decide +kernel

/-- The library's operator `step`, iterated from `(X, ∅)`: all doctors' offers are processed
simultaneously in each round, so the rounds differ from the printed one-at-a-time narrative. -/
theorem fourContract_step_trace :
    fourContract.step ⊤ = (univ, toDual {1, 2}) ∧
      fourContract.step^[2] ⊤ = ({0, 2, 3}, toDual {1, 2}) ∧
      fourContract.step^[3] ⊤ = ({0, 2, 3}, toDual {0, 1, 2}) ∧
      fourContract.step^[4] ⊤ = ({0, 3}, toDual {0, 1, 2}) ∧
      fourContract.step^[5] ⊤ = ({0, 3}, toDual univ) ∧
      fourContract.step ({0, 3}, toDual univ) = ({0, 3}, toDual univ) := by
  decide +kernel

theorem fourContract_optimal :
    fourContract.doctorOptimal = {0, 3} ∧ fourContract.hospitalOptimal = {0, 3} := by
  decide +kernel

/-! #### Sequential cumulative offers (illustration only) -/

variable {D H X : Type} [DecidableEq D] [DecidableEq X] [Fintype X]

/-- A sequential cumulative-offer run from the offers `P` so far: each offer is new, made by a
doctor none of whose contracts is held, and is that doctor's best contract not rejected by the
hospitals from `P`. Hospitals hold `chooseH P`. -/
def RunValid (m : Market D H X) : Finset X → List X → Prop
  | _, [] => True
  | P, x :: xs => x ∉ P ∧ (∀ y ∈ m.chooseH P, m.doctor y ≠ m.doctor x) ∧
      m.doctorChoice (m.doctor x) (univ \ m.rejectH P) = some x ∧ RunValid m (insert x P) xs

instance decidableRunValid (m : Market D H X) : ∀ P l, Decidable (RunValid m P l)
  | _, [] => isTrue trivial
  | P, x :: xs =>
    have := decidableRunValid m (insert x P) xs
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Doctor `d`'s best unrejected contract, if any, is held. Stopping requires it for all doctors. -/
def RunDone (m : Market D H X) (P : Finset X) (d : D) : Prop :=
  ∀ x, m.doctorChoice d (univ \ m.rejectH P) = some x → x ∈ m.chooseH P

instance (m : Market D H X) (P : Finset X) (d : D) : Decidable (RunDone m P d) :=
  inferInstanceAs (Decidable (∀ _, _ → _))

/-- The printed order `x₁', x₂, x₁, y₂`: after `x₁'` and `x₂`, `h₁` holds `x₂`; after `x₁`, it
holds `x₁` and rejects `x₂`; `y₂` is held by `h₂`. Outcome `{x₁, y₂}`. -/
theorem fourContract_printed_order :
    RunValid fourContract ∅ [1, 2, 0, 3] ∧
      fourContract.chooseH {1, 2} = {2} ∧ fourContract.chooseH {1, 2, 0} = {0} ∧
      fourContract.chooseH {1, 2, 0, 3} = {0, 3} ∧
      ∀ d, RunDone fourContract {1, 2, 0, 3} d := by
  decide +kernel

/-- Exercise 12.1: `d₂` offers first. The outcome is again `{x₁, y₂}`. -/
theorem ex12_1 :
    RunValid fourContract ∅ [2, 1, 0, 3] ∧
      fourContract.chooseH {2, 1} = {2} ∧ fourContract.chooseH {2, 1, 0} = {0} ∧
      fourContract.chooseH {2, 1, 0, 3} = {0, 3} ∧
      ∀ d, RunDone fourContract {2, 1, 0, 3} d := by
  decide +kernel

/-! ### Failure without IRC -/

/-- Two doctors with one contract each at one hospital choosing by `noIRC`. -/
def noIRCMarket : PreMarket (Fin 2) Unit (Fin 2) where
  doctor := id
  hospital _ := ()
  dpref d := [d]
  dpref_doctor := by decide
  choose _ := noIRC.choose
  choose_subset _ := noIRC.choose_subset

/-- `(∅, {a, b})` is a fixed point of `step`, its intersection `∅` is blocked by `Z = {a}`, and
`{a}` and `{b}` are stable. -/
theorem noIRC_fixed_not_stable :
    noIRCMarket.step (∅, toDual univ) = (∅, toDual univ) ∧
      ¬ noIRCMarket.IsStable (∅ ∩ univ) ∧
      ({0} : Finset (Fin 2)) = noIRCMarket.choose () (∅ ∪ {0}) ∧
      {0} ⊆ noIRCMarket.chooseD (∅ ∪ {0}) ∧ ({0} : Finset (Fin 2)) ≠ noIRCMarket.choose () ∅ ∧
      noIRCMarket.IsStable {0} ∧ noIRCMarket.IsStable {1} := by
  decide +kernel

/-! ### Exercise 12.2 -/

/-- Exercise 12.2: under substitutes the operator is monotone. -/
example {D H X : Type} [DecidableEq X] [Fintype X] (m : Market D H X) (hs : m.Substitutes) :
    Monotone m.step :=
  (m.stepHom hs).monotone

/-! ### Exercise 12.3: substitutes and IRC without the law of aggregate demand -/

/-- One hospital and doctors `a = 0`, `b = 1`, `c = 2`, one contract each:
`C(S) = {c}` if `c ∈ S`, otherwise `S ∩ {a, b}`. -/
def sizeDrop : Market (Fin 3) Unit (Fin 3) :=
  Market.ofRanked id (fun _ => ()) (fun d => [d]) (by decide)
    (fun _ => [{2}, {0, 1}, {0}, {1}]) (by decide) (by decide)

theorem sizeDrop_table (S : Finset (Fin 3)) :
    sizeDrop.choose () S = if 2 ∈ S then {2} else S ∩ {0, 1} := by
  revert S
  decide +kernel

theorem sizeDrop_reject_table (S : Finset (Fin 3)) :
    (sizeDrop.hospitalChoiceFn ()).reject S = if 2 ∈ S then S \ {2} else ∅ := by
  revert S
  decide +kernel

theorem sizeDrop_conditions :
    (sizeDrop.hospitalChoiceFn ()).Substitutes ∧ (sizeDrop.hospitalChoiceFn ()).IRC ∧
      ¬ (sizeDrop.hospitalChoiceFn ()).LawOfAggregateDemand := by
  unfold ChoiceFn.Substitutes ChoiceFn.IRC ChoiceFn.LawOfAggregateDemand
  decide +kernel

/-- Exercise 12.3, blocked allocations, each with a named blocking set. -/
theorem ex12_3_blocked :
    sizeDrop.IsIndividuallyRational ∅ ∧ sizeDrop.Blocks ∅ () {0} ∧ sizeDrop.Blocks ∅ () {2} ∧
      sizeDrop.IsIndividuallyRational {0} ∧ sizeDrop.Blocks {0} () {2} ∧
      sizeDrop.IsIndividuallyRational {1} ∧ sizeDrop.Blocks {1} () {2} ∧
      sizeDrop.IsIndividuallyRational {0, 1} ∧ sizeDrop.Blocks {0, 1} () {2} := by
  decide +kernel

/-- Exercise 12.3, allocations containing `c` and another contract are not individually rational
for the hospital, which chooses only `c`. -/
theorem ex12_3_not_ir :
    sizeDrop.chooseH {0, 2} = {2} ∧ sizeDrop.chooseH {1, 2} = {2} ∧
      sizeDrop.chooseH {0, 1, 2} = {2} ∧ ¬ sizeDrop.IsIndividuallyRational {0, 2} ∧
      ¬ sizeDrop.IsIndividuallyRational {1, 2} ∧ ¬ sizeDrop.IsIndividuallyRational {0, 1, 2} := by
  decide +kernel

/-- Exercise 12.3, `{c}` is the unique stable allocation. -/
theorem ex12_3_stable (Y : Finset (Fin 3)) : sizeDrop.IsStable Y ↔ Y = {2} := by
  revert Y
  decide +kernel

/-! ### Boundary cases for rankings and offer histories -/

/-- With ranking `0, 0, 1, 2` and quota two, adding `0` to the menu fills both slots with the
same contract. The number of distinct choices falls from two to one despite substitutes. -/
theorem repeated_ranking_demand_drop :
    let C := ChoiceFn.topQ ([0, 0, 1, 2] : List (Fin 3)) 2
    C.choose {1, 2} = {1, 2} ∧ C.choose {0, 1, 2} = {0} ∧ C.Substitutes ∧
      ¬ C.LawOfAggregateDemand := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ChoiceFn.topQ_substitutes _ _, ?_⟩
  intro h
  have hcard := h {1, 2} {0, 1, 2} (by decide)
  revert hcard
  decide +kernel

/-- After offer `1`, doctor `0`'s best contract is held, but doctor `1` can still offer `2`. -/
theorem one_doctor_done :
    RunValid fourContract ∅ [1] ∧ RunDone fourContract {1} 0 ∧ ¬ RunDone fourContract {1} 1 ∧
      RunValid fourContract {1} [2] := by decide +kernel

end MathlibExtTest.GameTheory.Matching.ContractsExercises
