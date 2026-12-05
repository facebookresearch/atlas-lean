/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SemigroupPresentation

/-! Focused tests for semigroup presentations and quasi-identities. -/

open PresentedSemigroup

private abbrev a : FreeSemigroup Bool := FreeSemigroup.of false
private abbrev b : FreeSemigroup Bool := FreeSemigroup.of true

private def rels (u v : FreeSemigroup Bool) : Prop := u = a * a ∧ v = a

-- A relation can be applied after a prefix and before a suffix, and used backwards.
example : mk rels ((b * a) * b) = mk rels ((b * (a * a)) * b) :=
  mk_eq_mk_iff_rewrites.mpr (.single (Or.inr (.both b b ⟨rfl, rfl⟩)))

-- Either surrounding word can be absent; the replacement can also be the whole word.
example : mk rels (b * (a * a)) = mk rels (b * a) :=
  mk_eq_mk_iff_rewrites.mpr (.single (Or.inl (.left b ⟨rfl, rfl⟩)))

example : mk rels ((a * a) * b) = mk rels (a * b) :=
  mk_eq_mk_iff_rewrites.mpr (.single (Or.inl (.right b ⟨rfl, rfl⟩)))

example : mk rels (a * a) = mk rels a :=
  mk_eq_mk_iff_rewrites.mpr (.single (Or.inl (.bare ⟨rfl, rfl⟩)))

private def noRels (_ _ : FreeSemigroup Bool) : Prop := False

-- With no equations, evaluation back in the free semigroup separates the generators.
example : mk noRels a ≠ mk noRels b := by
  let g : PresentedSemigroup noRels →ₙ* FreeSemigroup Bool :=
    lift FreeSemigroup.of (fun _ _ h => False.elim h)
  intro h
  have hab : a = b := by
    simpa only [g, lift_mk, FreeSemigroup.lift_of] using congrArg g h
  have hn : false = true := congrArg FreeSemigroup.head hab
  cases hn

private def premiseExample : QuasiIdentity Bool :=
  ⟨[(a * a, a)], (b * (a * a)) * b, (b * a) * b⟩

-- The premise can be used inside a larger word, under every realizing assignment.
example : premiseExample.HoldsIn (FreeSemigroup Bool) := by
  apply (premiseExample.holdsIn_iff_forall_hom _).mpr
  intro g
  apply congrArg g
  exact mk_eq_mk_iff_rewrites.mpr (.single (Or.inl (.both b b (by simp [
    QuasiIdentity.premiseRelation, premiseExample]))))

private def emptyPremises : QuasiIdentity Bool := ⟨[], a, b⟩

-- With no premises this is a universal identity and the free semigroup refutes it.
example : ¬emptyPremises.HoldsIn (FreeSemigroup Bool) := by
  intro h
  have hab := h FreeSemigroup.of (by simp [emptyPremises])
  have hn : false = true := congrArg FreeSemigroup.head (show a = b by
    simpa only [emptyPremises, FreeSemigroup.lift_of] using hab)
  cases hn
