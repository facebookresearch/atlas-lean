/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.LTLTranslation

/-!
# Tests for the translation of LTL into first-order logic of order

The word `alternating` has the letter `false` at even positions and `true` at odd ones, and the
one atom holds at the letter `true`.
-/

namespace Cslib.LTL.Word

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

-- The translation as the existence of a formula with one free variable, for every LTL formula.
example {Atom A : Type*} [Finite A] (valuation : A → Atom → Prop) (φ : Formula Atom) :
    ∃ ψ : (orderWordLanguage A).Formula (Fin 1), ∀ (w : ωSequence A) (k : ℕ),
      SatisfiesAt valuation w k φ ↔ @Formula.Realize _ ℕ (omegaWordStructure w) _ ψ fun _ => k :=
  ⟨toFO valuation φ, satisfiesAt_iff_realize_toFO valuation φ⟩

private def alternating : ωSequence Bool := ⟨fun n => n % 2 == 1⟩

private def holds (b : Bool) (_ : Unit) : Prop := b = true

private def p : Formula Unit := .atom ()

-- The translation of the atom, unfolded by hand: it holds exactly at the odd positions.
example (k : ℕ) :
    @Formula.Realize _ ℕ (omegaWordStructure alternating) _ (toFO holds p) (fun _ => k) ↔
      k % 2 = 1 := by
  simp only [toFO, toFOAt, p, Formula.Realize, BoundedFormula.realize_iSup,
    BoundedFormula.realize_rel₁, relMap_omegaWord_letter, Matrix.cons_val_zero, Term.realize_var,
    Sum.elim_inl]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    simp only [holds] at ha
    subst ha
    simpa [alternating] using h
  · intro h
    exact ⟨⟨true, rfl⟩, by simp [alternating, h]⟩

-- The translation of next of the atom, unfolded by hand: it holds at position 0, whose successor
-- 1 carries `true`, and fails at position 1, whose successor 2 carries `false`.
example :
    @Formula.Realize _ ℕ (omegaWordStructure alternating) _ (toFO holds (.next p)) (fun _ => 0) ∧
      ¬ @Formula.Realize _ ℕ (omegaWordStructure alternating) _ (toFO holds (.next p))
        (fun _ => 1) := by
  simp only [toFO, toFOAt, p, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_iSup, BoundedFormula.realize_rel₁, relMap_omegaWord_lt,
    relMap_omegaWord_letter, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_relabel,
    Term.realize_var, Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
    id, Fin.snoc_last, Fin.snoc_castSucc, not_exists, not_and]
  refine ⟨⟨1, ⟨by omega, fun z hz hz1 => by omega⟩, ⟨true, rfl⟩, rfl⟩, ?_⟩
  intro y ⟨hy, hmin⟩ ⟨a, ha⟩ hya
  simp only [holds] at ha
  subst ha
  have : y = 2 := by
    by_contra hne
    exact hmin 2 (by omega) (by omega)
  subst this
  simp [alternating] at hya

-- At position 0 the atom fails, and next of the atom holds.
example :
    ¬ @Formula.Realize _ ℕ (omegaWordStructure alternating) _ (toFO holds p) (fun _ => 0) ∧
      @Formula.Realize _ ℕ (omegaWordStructure alternating) _ (toFO holds (.next p))
        (fun _ => 0) := by
  rw [← satisfiesAt_iff_realize_toFO, ← satisfiesAt_iff_realize_toFO, satisfiesAt_next,
    p, satisfiesAt_atom, satisfiesAt_atom]
  simp [holds, alternating]

-- `G F p` holds at every position, as the atom holds at every odd position.
example (k : ℕ) :
    @Formula.Realize _ ℕ (omegaWordStructure alternating) _
      (toFO holds (Formula.always (Formula.eventually p))) (fun _ => k) := by
  rw [← satisfiesAt_iff_realize_toFO, satisfiesAt_always]
  intro j
  rw [satisfiesAt_eventually]
  refine ⟨if (k + j) % 2 = 1 then 0 else 1, ?_⟩
  rw [p, satisfiesAt_atom]
  split_ifs with h <;> simp [holds, alternating] <;> omega

-- `¬p U p` holds at position 0: the atom first holds at position 1, and fails at position 0.
example :
    @Formula.Realize _ ℕ (omegaWordStructure alternating) _
      (toFO holds (.until (.not p) p)) (fun _ => 0) := by
  rw [← satisfiesAt_iff_realize_toFO, SatisfiesAt, Satisfies.until_iff]
  refine ⟨1, ?_, fun j hj => ?_⟩
  · rw [p, satisfiesAt_atom]
    simp [holds, alternating]
  · obtain rfl : j = 0 := by omega
    rw [SatisfiesAt, p]
    simp [Satisfies, holds, alternating]

end Cslib.LTL.Word
