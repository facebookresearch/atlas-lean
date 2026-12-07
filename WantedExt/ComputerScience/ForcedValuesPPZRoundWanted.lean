/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Basic
public import CSLibExt.Algorithms.Lean.Random.RandomlyPermute.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Cslib.Logic.LegacyPL.PPZ

open scoped BigOperators

/-- Uniform mass on a nonempty finite sample space. -/
public noncomputable def uniformFinite (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- Legal suffix draws for the supplied Fisher–Yates executor. -/
public abbrev Draws (n : Nat) := (i : Fin n) → Fin (n - i.val)

public instance drawsNonempty (n : Nat) : Nonempty (Draws n) :=
  ⟨fun i => ⟨0, by omega⟩⟩

/-- A partial assignment records unset variables with `none`. -/
public abbrev PartialAssignment := Nat → Option Bool

/-- Process an ordering, consulting the updated assignment before each write.
The independent coin indexed by a variable supplies the value when that variable is not forced. -/
public def assignInOrder {n : Nat}
    (forcedValue : PartialAssignment → Nat → Option Bool) (coins : Fin n → Bool)
    (order : List (Fin n)) (initial : PartialAssignment) : PartialAssignment :=
  order.foldl (fun τ x =>
    Function.update τ x.val (some ((forcedValue τ x.val).getD (coins x)))) initial

/-- The operations whose joint specification defines one PPZ round. -/
public structure RoundData (n : Nat) where
  forced : CNF → PartialAssignment → Nat → Bool → Prop
  forcedValue : CNF → PartialAssignment → Nat → Option Bool
  round : CNF → PMF (Nat → Bool)
  succeeds : CNF → (Nat → Bool) → Prop

open scoped Classical in
/-- **Forced values and one PPZ round.** For a CNF formula on the variables `Fin n`
(indexed by `0, …, n - 1` in the natural-number CNF representation), an unset variable is
forced by a clause containing its literal, falsifying every literal on another variable,
and containing no opposite literal on the target variable. Repeated target literals do
not change forcing. If both polarities are forced, the forced value is `true` (polarity 1).
Uniform legal suffix draws are passed to the existing Fisher–Yates executor, whose ordering
has the uniform permutation law. Independent fair coins supply each unforced variable's
value, and forcing is recomputed from the current assignment. Every variable is set, and
success means that the assignment actually produced satisfies every clause.

Source: R. Paturi, P. Pudlák and F. Zane, “Satisfiability Coding Lemma”,
38th IEEE Symposium on Foundations of Computer Science (FOCS), 1997. -/
public def_wanted forcedValues_ppzRound (n : Nat) :
    {data : RoundData n //
      (∀ (φ : CNF) (τ : PartialAssignment) (x : Nat) (b : Bool),
        data.forced φ τ x b ↔
          τ x = none ∧ ∃ C ∈ φ, (x, b) ∈ C ∧ (x, !b) ∉ C ∧
            ∀ literal ∈ C, literal.1 ≠ x → τ literal.1 = some (!literal.2)) ∧
      (∀ (φ : CNF) (τ : PartialAssignment) (x : Nat),
        data.forcedValue φ τ x =
          if data.forced φ τ x true then some true
          else if data.forced φ τ x false then some false else none) ∧
      ((uniformFinite (Draws n)).map (fun draws =>
          (Cslib.Algorithms.Lean.TimeM.randomlyPermute
            (Vector.ofFn (fun x : Fin n => x)) draws).ret) =
        (uniformFinite (Equiv.Perm (Fin n))).map (fun π => Vector.ofFn (fun x => π x))) ∧
      (∀ (φ : CNF) (_hvars : ∀ C ∈ φ, ∀ literal ∈ C, literal.1 < n),
        data.round φ =
          (uniformFinite (Draws n)).bind (fun draws =>
            (uniformFinite (Fin n → Bool)).map (fun coins =>
              let order := (Cslib.Algorithms.Lean.TimeM.randomlyPermute
                (Vector.ofFn (fun x : Fin n => x)) draws).ret.toList
              let τ := assignInOrder (data.forcedValue φ) coins order (fun _ => none)
              fun x => (τ x).getD false))) ∧
      (∀ (φ : CNF) (draws : Draws n) (coins : Fin n → Bool) (x : Fin n),
        let order := (Cslib.Algorithms.Lean.TimeM.randomlyPermute
          (Vector.ofFn (fun y : Fin n => y)) draws).ret.toList
        (assignInOrder (data.forcedValue φ) coins order (fun _ => none)) x.val ≠ none) ∧
      (∀ (φ : CNF) (assignment : Nat → Bool),
        data.succeeds φ assignment ↔
          ∀ C ∈ φ, ∃ literal ∈ C, assignment literal.1 = literal.2)}

end Cslib.Logic.LegacyPL.PPZ
