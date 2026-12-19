/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.AdjointTransport

private def readFalse (p : Bool → Prop) : Prop := p false

private def extendForall (p : Prop) (b : Bool) : Prop := b = false → p

private def extendExists (p : Prop) (b : Bool) : Prop := b = false ∧ p

private theorem readFalse_left : GaloisConnection readFalse extendForall := by
  intro x p
  constructor
  · intro h b hb e
    subst b
    exact h hb
  · intro h hx
    exact h false hx rfl

private theorem readFalse_right : GaloisConnection extendExists readFalse := by
  intro p x
  constructor
  · intro h hp
    exact h false ⟨rfl, hp⟩
  · intro h b hb
    obtain ⟨rfl, hp⟩ := hb
    exact h hp

private def forceTrueCoordinate : (Bool → Prop) →o (Bool → Prop) :=
  ⟨fun p b => b = true ∨ p b, fun _ _ h b hp => hp.imp id (h b)⟩

private abbrev propIdentity : Prop →o Prop := OrderHom.id

private theorem readFalse_commute (p : Bool → Prop) :
    readFalse (forceTrueCoordinate p) = propIdentity (readFalse p) := by
  change (false = true ∨ p false) = p false
  exact propext ⟨fun h => h.elim (fun e => Bool.noConfusion e) id, Or.inr⟩

-- The false coordinate follows the identity, despite the nonidentity update at true.
example : ¬ readFalse forceTrueCoordinate.lfp := by
  rw [readFalse_left.l_lfp_eq_of_commute forceTrueCoordinate propIdentity readFalse_commute]
  exact propIdentity.lfp_le (a := False) le_rfl

example : readFalse forceTrueCoordinate.gfp := by
  rw [readFalse_right.u_gfp_eq_of_commute propIdentity forceTrueCoordinate readFalse_commute]
  exact propIdentity.le_gfp (a := True) le_rfl trivial

private def alwaysTrue (_ : Prop) : Prop := True

-- A monotone commuting map alone can move the least fixed point to a larger fixed point.
example : Monotone alwaysTrue ∧
    (∀ p, alwaysTrue (propIdentity p) = propIdentity (alwaysTrue p)) ∧
    alwaysTrue propIdentity.lfp ≠ propIdentity.lfp := by
  refine ⟨fun _ _ _ h => h, fun _ => rfl, ?_⟩
  intro h
  have hlfp : propIdentity.lfp := h ▸ (show alwaysTrue propIdentity.lfp from trivial)
  exact propIdentity.lfp_le (a := False) le_rfl hlfp
