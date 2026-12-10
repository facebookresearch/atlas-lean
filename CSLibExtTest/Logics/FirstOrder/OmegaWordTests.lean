/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.OmegaWord
import Mathlib.Data.Fintype.Defs

/-!
# Tests for first-order logic of order over infinite words

The alternating word starts with `false, true, false`. The tests use free-variable assignments
and Mathlib's formula semantics, and use explicit witnesses for quantified goals.
-/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

private def alternating : ωSequence Bool := ⟨fun n => n % 2 == 1⟩

private def positions (b : Bool) : ℕ := if b then 1 else 0

local instance : (orderWordLanguage Bool).Structure ℕ := omegaWordStructure alternating

example (n : ℕ) : IsEmpty ((orderWordLanguage Bool).Functions n) := inferInstance

-- Position 0 has only `false`; position 1 has only `true`.
example :
    ((orderWordLetter false).formula₁ (.var false) ⊓
      (orderWordLetter true).formula₁ (.var true)).Realize positions := by
  simp only [Formula.realize_inf, Formula.realize_rel₁, relMap_omegaWord_letter,
    Matrix.cons_val_zero, Term.realize_var]
  decide

example :
    ((orderWordLetter true).formula₁ (.var false) ⊔
      (orderWordLetter false).formula₁ (.var true)).not.Realize positions := by
  simp only [Formula.realize_not, Formula.realize_sup, Formula.realize_rel₁,
    relMap_omegaWord_letter, Matrix.cons_val_zero, Term.realize_var]
  decide

-- The order is forward, strict, and not just the immediate-successor relation.
example : ((orderWordLt (A := Bool)).formula₂ (.var false) (.var true)).Realize positions := by
  simp [positions]

example :
    ((orderWordLt (A := Bool)).formula₂ (.var true) (.var false) ⊔
      orderWordLt.formula₂ (.var false) (.var false)).not.Realize positions := by
  simp [positions]

example : ((orderWordLt (A := Bool)).formula₂ (.var false) (.var true)).Realize
    (fun b => if b then (2 : ℕ) else 0) := by simp

-- Equality compares positions, not names or the letters at those positions.
example : ((Term.var false : (orderWordLanguage Bool).Term Bool).equal (.var true)).Realize
    (fun _ => (0 : ℕ)) := by simp

example : ((Term.var false : (orderWordLanguage Bool).Term Bool).equal (.var true)).not.Realize
    (fun b => if b then (2 : ℕ) else 0) := by simp

-- In the sentence ∀x ∃y, x < y, use y = x + 1.
example : ((orderWordLt.boundedFormula₂ (.var (.inr 0)) (.var (.inr 1)) :
    (orderWordLanguage Bool).BoundedFormula Empty 2).ex.all).Realize
    (Empty.elim : Empty → ℕ) Fin.elim0 := by
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₂, relMap_omegaWord_lt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Term.realize_var, Sum.elim_inr]
  change ∀ n : ℕ, ∃ m : ℕ, n < m
  exact fun n => ⟨n + 1, Nat.lt_succ_self n⟩

-- At a free variable assigned 0, ∃y, y < x is false.
example : ¬ ((orderWordLt.boundedFormula₂ (.var (.inr 0)) (.var (.inl false)) :
    (orderWordLanguage Bool).BoundedFormula Bool 1).ex).Realize positions Fin.elim0 := by
  simp [positions]

end Cslib.Logic.FOL
