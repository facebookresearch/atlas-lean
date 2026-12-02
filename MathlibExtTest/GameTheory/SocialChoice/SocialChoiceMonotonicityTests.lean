/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite

namespace MathlibExtTest.GameTheory.SocialChoice.Monotonicity

open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted

private def ballot (top : Bool) : StrictTotalOrder Bool where
  lt a b := a = top ∧ b ≠ top
  irrefl _ h := h.2 h.1
  trans hab hbc := (hab.2 hbc.1).elim
  total {a b} h := by
    cases a <;> cases b <;> cases top <;> simp_all

private def vote (b : Bool) : Profile Bool Unit := fun _ => ballot b

private noncomputable def bottom (p : Profile Bool Unit) : Bool := by
  classical
  exact if (p ()).lt false true then true else false

private theorem bottom_vote (b : Bool) : bottom (vote b) = b.not := by
  classical
  cases b
  · have h : (vote false ()).lt false true := by
      change false = false ∧ true ≠ false
      decide
    simp [bottom, h]
  · have h : ¬ (vote true ()).lt false true := by
      change ¬ (false = true ∧ true ≠ true)
      decide
    simp [bottom, h]

example (b : Bool) : IsMaskinMonotone (fun _ : Profile Bool Unit => b) :=
  fun _ _ _ => rfl

example (b : Bool) : IsSingleVoterMonotone (fun _ : Profile Bool Unit => b) :=
  fun _ _ _ _ h => (h rfl).elim

example : ¬ IsMaskinMonotone bottom := by
  intro h
  have hp := h (vote false) (vote true) (by
    intro i b hb
    rw [bottom_vote] at hb
    change true = false ∧ b ≠ false at hb
    exact absurd hb.1 (by decide))
  simp [bottom_vote] at hp

example : ¬ IsSingleVoterMonotone bottom := by
  intro h
  have hd : DiffAtMostAt (vote false) (vote true) () := by
    intro i hi
    cases i
    exact (hi rfl).elim
  have hp := (h (vote false) (vote true) () hd (by simp [bottom_vote])).1
  rw [bottom_vote, bottom_vote] at hp
  change true = false ∧ false ≠ false at hp
  exact absurd hp.1 (by decide)

end MathlibExtTest.GameTheory.SocialChoice.Monotonicity
