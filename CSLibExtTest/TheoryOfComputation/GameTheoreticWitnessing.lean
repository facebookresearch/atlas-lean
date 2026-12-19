/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.GameTheoreticWitnessing
import Mathlib.Tactic.FinCases

/-!
# Tests for game-theoretic witnessing

In a two-round game, the first witness copies the input and the second copies
the falsifier's first answer.
-/

namespace Cslib.Logic.GameTheoreticWitnessingTests

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.GameTheoreticWitnessingWanted

universe u v

variable {L : Language.{u, v}}

private def boundFormula (zero : L.Constants) : L.Formula (Fin 2) :=
  (Term.var 0).equal (Term.var 1) ⊔ (Term.var 0).equal zero.term

private def copyGame (L : Language.{u, v}) : BoundedAlternation L 2 where
  bound n := if h : n = 0 then .var (.inl 0) else .var (.inr ⟨n - 1, by omega⟩)
  matrix := (Term.var (Sum.inr (0 : Fin 4))).bdEqual (Term.var (Sum.inl (0 : Fin 1))) ⊓
    (Term.var (Sum.inr (2 : Fin 4))).bdEqual (Term.var (Sum.inr (1 : Fin 4)))

private def copyStrategy (L : Language.{u, v}) : QuasiStrategy L where
  length := 2
  move i := if h : i.val = 0 then .var (.inl 0) else .var (.inr ⟨1, by omega⟩)
  parent i := ⟨i, by omega⟩

private theorem bound_accepts_equal {M : Type*} [L.Structure M] (zero : L.Constants) {a b : M}
    (h : a = b) : (boundFormula zero).Realize ![a, b] :=
  Formula.realize_sup.mpr (Or.inl (Formula.realize_equal.mpr h))

private theorem copy_wins (T : L.Theory) (zero : L.Constants) :
    (copyStrategy L).IsUniversalWinning T (boundFormula zero) (copyGame L) := by
  let τ := copyStrategy L
  have depth_zero : τ.depth 0 = 0 := by
    rw [QuasiStrategy.depth, WellFounded.Nat.fix_eq, dite_eq_left rfl]
  have depth_one : τ.depth 1 = 1 := by
    rw [QuasiStrategy.depth, WellFounded.Nat.fix_eq, dite_eq_right (by decide : (1 : ℕ) ≠ 0),
      dite_eq_left (show (1 : ℕ) - 1 < τ.length from (by decide : 0 < 2))]
    with_unfolding_all change τ.depth 0 + 1 = 1
    rw [depth_zero]
  have depth_two : τ.depth 2 = 2 := by
    rw [QuasiStrategy.depth, WellFounded.Nat.fix_eq, dite_eq_right (by decide : (2 : ℕ) ≠ 0),
      dite_eq_left (show (2 : ℕ) - 1 < τ.length from (by decide : 1 < 2))]
    with_unfolding_all change τ.depth 1 + 1 = 2
    rw [depth_one]
  have transcript (M : Type (max u v)) [L.Structure M] (x : M) (a : ℕ → M) :
      let h := τ.history x a
      h 0 = x ∧ h 2 = a 0 ∧ τ.path x h 2 0 = x ∧
        τ.path x h 2 1 = a 0 ∧ τ.path x h 2 2 = a 0 := by
    let h := τ.history x a
    change h 0 = x ∧ h 2 = a 0 ∧ τ.path x h 2 0 = x ∧
      τ.path x h 2 1 = a 0 ∧ τ.path x h 2 2 = a 0
    have h0 : h 0 = x := rfl
    have h1 : h 1 = a 0 := rfl
    have h2 : h 2 = a 0 := rfl
    have path_zero : τ.path x h 0 = fun _ ↦ x := by
      rw [QuasiStrategy.path, WellFounded.Nat.fix_eq, dite_eq_left rfl]
    have path_one : τ.path x h 1 = Function.update (Function.update (fun _ ↦ x) 0 (h 0))
        1 (h 1) := by
      rw [QuasiStrategy.path, WellFounded.Nat.fix_eq, dite_eq_right (by decide : (1 : ℕ) ≠ 0),
        dite_eq_left (show (1 : ℕ) - 1 < τ.length from (by decide : 0 < 2))]
      with_unfolding_all
        change Function.update (Function.update (τ.path x h 0) (2 * τ.depth 0) (h 0))
          (2 * τ.depth 0 + 1) (h 1) = _
      rw [depth_zero, path_zero]
    have path_two : τ.path x h 2 = Function.update (Function.update (τ.path x h 1) 2 (h 2))
        3 (h 3) := by
      conv_lhs =>
        rw [QuasiStrategy.path, WellFounded.Nat.fix_eq, dite_eq_right (by decide : (2 : ℕ) ≠ 0),
          dite_eq_left (show (2 : ℕ) - 1 < τ.length from (by decide : 1 < 2))]
      with_unfolding_all
        change Function.update (Function.update (τ.path x h 1) (2 * τ.depth 1) (h 2))
          (2 * τ.depth 1 + 1) (h 3) = _
      rw [depth_one]
    refine ⟨h0, h2, ?_⟩
    simp [path_two, path_one, h0, h1, h2]
  change τ.IsUniversalWinning T (boundFormula zero) (copyGame L)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · change τ.depth 0 < 2
      rw [depth_zero]
      decide
    · change τ.depth 1 < 2
      rw [depth_one]
      decide
  · intro M _ _ x a _ i
    obtain ⟨h0, h2, _, hp, _⟩ := transcript M x a
    let h := τ.history x a
    fin_cases i
    · change (boundFormula zero).Realize ![h 0, ((copyGame L).bound (2 * τ.depth 0)).realize
        (Sum.elim (fun _ ↦ x) fun j : Fin (2 * τ.depth 0) ↦ τ.path x h 1 j)]
      rw [depth_zero]
      apply bound_accepts_equal
      exact h0
    · change (boundFormula zero).Realize ![h 2, ((copyGame L).bound (2 * τ.depth 1)).realize
        (Sum.elim (fun _ ↦ x) fun j : Fin (2 * τ.depth 1) ↦ τ.path x h 2 j)]
      rw [depth_one]
      apply bound_accepts_equal
      exact h2.trans hp.symm
  · intro M _ _ x a _
    obtain ⟨_, _, h0, h1, h2⟩ := transcript M x a
    refine ⟨2, Nat.le_refl _, depth_two, ?_⟩
    change ((copyGame L).matrix).Realize (fun _ ↦ x) (fun i ↦ τ.path x (τ.history x a) 2 i)
    simp [copyGame, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, h0, h1, h2]

private theorem bound_isQF (zero : L.Constants) : (boundFormula zero).IsQF :=
  BoundedFormula.IsQF.sup (.of_isAtomic (.equal _ _)) (.of_isAtomic (.equal _ _))

private theorem copy_isQF : (copyGame L).matrix.IsQF :=
  BoundedFormula.IsQF.inf (.of_isAtomic (.equal _ _)) (.of_isAtomic (.equal _ _))

private theorem bound_zero (T : L.Theory) (zero : L.Constants) :
    Provable (Formula.relabel Empty.elim '' T)
      ((boundFormula zero).subst ![(zero.term : L.Term ℕ), Term.var 0]) := by
  apply provable_of_models_general
  rw [Theory.models_formula_iff]
  intro M a
  rw [Formula.Realize, BoundedFormula.realize_subst, Formula.boundedFormula_realize_eq_realize]
  apply Formula.realize_sup.mpr
  right
  rw [Formula.realize_equal]
  change (zero.term : L.Term ℕ).realize a = (zero.term : L.Term (Fin 2)).realize _
  rw [Term.realize_constants, Term.realize_constants]

variable (T : L.Theory) (hT : ∀ σ ∈ T, σ.IsUniversal) (zero : L.Constants)
  (hite : ClosedUnderIfThenElse T)

example : Provable (Formula.relabel Empty.elim '' T)
    (Formula.relabel (Empty.elim : Empty → ℕ) ((copyGame L).toSentence (boundFormula zero))) :=
  (game_theoretic_witnessing T hT (boundFormula zero) (bound_isQF zero) zero (bound_zero T zero) hite
    (copyGame L) copy_isQF).mpr ⟨copyStrategy L, copy_wins T zero⟩

example (h : Provable (Formula.relabel Empty.elim '' T)
    (Formula.relabel (Empty.elim : Empty → ℕ) ((copyGame L).toSentence (boundFormula zero)))) :
    ∃ τ : QuasiStrategy L, (∀ i, τ.depth (τ.parent i) < 2) ∧
      ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] (x : M) (answer : ℕ → M),
        (∀ i, τ.FalsifierValid (boundFormula zero) (copyGame L) x (τ.history x answer) i) →
          (∀ i, τ.TruthifierValid (boundFormula zero) (copyGame L) x (τ.history x answer) i) ∧
          ∃ j ≤ τ.length, τ.IsWinningNode (copyGame L) x (τ.history x answer) j := by
  obtain ⟨τ, hτ⟩ := (game_theoretic_witnessing T hT (boundFormula zero) (bound_isQF zero)
    zero (bound_zero T zero) hite (copyGame L) copy_isQF).mp h
  exact ⟨τ, hτ.1.1, fun M _ _ x answer ha ↦
    ⟨hτ.1.2 M x answer ha, hτ.2 M x answer ha⟩⟩

example (φ : BoundedAlternation L 0) (hφ : φ.matrix.IsQF)
    (h : Provable (Formula.relabel Empty.elim '' T)
      (Formula.relabel (Empty.elim : Empty → ℕ) (φ.toSentence (boundFormula zero)))) :
    ∃ τ : QuasiStrategy L, τ.length = 0 ∧ τ.IsUniversalWinning T (boundFormula zero) φ := by
  obtain ⟨τ, hτ⟩ := (game_theoretic_witnessing T hT (boundFormula zero) (bound_isQF zero)
    zero (bound_zero T zero) hite φ hφ).mp h
  refine ⟨τ, ?_, hτ⟩
  by_contra hn
  exact Nat.not_lt_zero _ (hτ.1.1 ⟨0, Nat.pos_of_ne_zero hn⟩)

end Cslib.Logic.GameTheoreticWitnessingTests
