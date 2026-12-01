/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.QuantifiedAnnouncements

open Cslib.Epistemic.QuantifiedAnnouncements

namespace QuantifiedAnnouncementsTest

private def model : Cslib.Epistemic.Model Bool Bool Bool :=
  ⟨fun a s t ↦ if a then True else s = t, fun w p ↦ w = p, ⟨false⟩⟩

private def atFalse : StaticFormula Bool Bool := ⟨.atom false, trivial⟩
private def truth : StaticFormula Bool Bool := ⟨.imp .bot .bot, ⟨trivial, trivial⟩⟩
private def falsity : StaticFormula Bool Bool := ⟨.bot, trivial⟩

private def informed : Set Bool := {a | a = false}
private def uninformed : Set Bool := {a | a = true}

private def knows (kind : Kind) : Formula Bool Bool kind := .know true (.static atFalse)

private theorem model_isS5 : model.IsS5 := by
  intro a
  cases a
  · exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

example : ¬ (.know true (.announce (.atom false) .bot) :
    Cslib.Epistemic.Formula Bool Bool).AnnCommonFree := id

example : ¬ (.imp (.atom false) (.common informed .bot) :
    Cslib.Epistemic.Formula Bool Bool).AnnCommonFree := And.right

example : ¬ (.imp (.common informed .bot) (.atom false) :
    Cslib.Epistemic.Formula Bool Bool).AnnCommonFree := And.left

example : ¬ (knows .arbitrary).Realize model false :=
  fun h ↦ Bool.noConfusion (h true trivial trivial)

example : (Formula.announce (.static atFalse) (knows .arbitrary)).Realize model false :=
  fun _ _ hv _ ↦ hv.2

-- False preconditions do not require the postcondition to hold.
example : (Formula.announce (.static falsity) (knows .arbitrary)).Realize model false :=
  False.elim

example : (Formula.arbitrary rfl (.static atFalse) : APAL Bool Bool).Realize model false :=
  fun _ _ ↦ rfl

example : ¬ (Formula.arbitrary rfl (.neg (knows .arbitrary))).Realize model false :=
  fun h ↦ h atFalse rfl (fun _ hv _ ↦ hv.2)

private theorem knowsOnInformed (a : {a : Bool // a ∈ informed}) :
    Cslib.Epistemic.SatAt model (fun _ ↦ True) (.know a.val atFalse.val) false := by
  intro v _ h
  have ha : a.val = false := a.property
  change (if a.val then True else false = v) at h
  rw [ha] at h
  exact h.symm

private theorem informedGuard {v : Bool}
    (hv : Profile.Holds (fun _ ↦ atFalse : Profile Bool Bool informed)
      model (fun _ ↦ True) v) : v = false :=
  hv ⟨false, rfl⟩ v trivial rfl

-- Announcing an actual fact requires knowing it, not merely that it is true.
example : ¬ Profile.Holds (fun _ ↦ atFalse : Profile Bool Bool uninformed)
    model (fun _ ↦ True) false :=
  fun h ↦ Bool.noConfusion (h ⟨true, rfl⟩ true trivial trivial)

example : ¬ (Formula.group rfl informed (.neg (knows .group))).Realize model false :=
  fun h ↦ h (fun _ ↦ atFalse) knowsOnInformed (fun _ hv _ ↦ informedGuard hv.2)

-- Even a false response cannot turn a truthful challenge into vacuous success.
example : ¬ (Formula.coalition rfl informed (.static falsity) : CAL Bool Bool).Realize
    model false := by
  intro h
  rcases h (fun _ ↦ truth) with ⟨_, h⟩
  exact (h (fun _ _ _ _ ↦ id)).2

private theorem complementUninformed (a : {a : Bool // a ∉ uninformed}) : a.val = false := by
  cases ha : a.val
  · rfl
  · exact False.elim (a.property ha)

-- For every truthful challenge, the informed responder can truthfully reveal the actual world.
example : (Formula.coalition rfl uninformed (knows .coalition)).Realize model false := by
  intro ρ
  refine ⟨fun _ ↦ atFalse, ?_⟩
  intro _
  constructor
  · intro a
    exact knowsOnInformed ⟨a.val, complementUninformed a⟩
  · intro v hv _
    have hr := hv.2.2 ⟨false, Bool.noConfusion⟩ v trivial rfl
    exact hr

example : Satisfiable (.static atFalse : APAL Bool Bool) :=
  ⟨Bool, model, model_isS5, false, rfl⟩

example : ¬ Valid (.static atFalse : APAL Bool Bool) :=
  fun h ↦ Bool.noConfusion (h Bool model model_isS5 true)

-- A static knowledge formula must see the restriction created by the announcement.
example : (Formula.announce (.static atFalse) (.static ⟨.know true (.atom false), trivial⟩) :
    APAL Bool Bool).Realize model false := fun _ _ hv _ ↦ hv.2

-- The inner guard becomes true only in the restriction, so it must enforce the false postcondition.
example : ¬ (Formula.announce (.static atFalse)
    (.announce (.static ⟨.know true (.atom false), trivial⟩) (.static falsity)) :
    APAL Bool Bool).Realize model false :=
  fun h ↦ h rfl (fun _ hv _ ↦ hv.2)

-- The inner announcement's truth set is evaluated in the current restriction.
example : (Formula.announce (.static atFalse)
    (.announce (.static ⟨.know true (.atom false), trivial⟩)
      (.neg (.know true (.static falsity)))) : APAL Bool Bool).Realize model false :=
  fun h₁ h₂ hk ↦ hk false ⟨⟨trivial, h₁⟩, h₂⟩ trivial

-- A later announcement cannot bring back worlds removed by an earlier one.
example : (Formula.announce (.static atFalse) (.announce (.static truth) (knows .arbitrary)) :
    APAL Bool Bool).Realize model false := fun _ _ _ hv _ ↦ hv.1.2

-- Quantification over public announcements does not evaluate a false announcement's postcondition.
example : (Formula.arbitrary rfl (.neg (.know true (.static falsity))) : APAL Bool Bool).Realize
    model false := fun _ hψ hk ↦ hk false ⟨trivial, hψ⟩ trivial

example : (Formula.group rfl informed (.neg (.know true (.static falsity))) : GAL Bool Bool).Realize
    model false := fun _ hρ hk ↦ hk false ⟨trivial, hρ⟩ trivial

-- The actual world survives a truthful challenge and the required truthful response.
example : ¬ (Formula.coalition rfl uninformed (.know true (.static falsity)) :
    CAL Bool Bool).Realize model false := by
  intro h
  obtain ⟨_, h⟩ := h (fun _ ↦ truth)
  obtain ⟨hσ, hk⟩ := h (fun _ _ _ _ ↦ id)
  exact hk false ⟨trivial, fun _ _ _ _ ↦ id, hσ⟩ trivial

-- The profile fails if only one of two members knows the announced fact.
example : ¬ Profile.Holds (fun _ ↦ atFalse : Profile Bool Bool Set.univ)
    model (fun _ ↦ True) false :=
  fun h ↦ Bool.noConfusion (h ⟨true, trivial⟩ true trivial trivial)

-- Even a tautological response leaves the challenge's restriction in force.
example : ¬ (Formula.coalition rfl informed (.neg (knows .coalition)) : CAL Bool Bool).Realize
    model false := by
  intro h
  obtain ⟨_, h⟩ := h (fun _ ↦ atFalse)
  obtain ⟨_, hn⟩ := h knowsOnInformed
  exact hn (fun v hv _ ↦ informedGuard hv.2.1)

-- The uninformed complement cannot reveal the fact known to the challenging agent.
example : ¬ (Formula.coalition rfl informed (knows .coalition) : CAL Bool Bool).Realize
    model false := by
  intro h
  obtain ⟨_, h⟩ := h (fun _ ↦ truth)
  obtain ⟨hσ, hk⟩ := h (fun _ _ _ _ ↦ id)
  refine Bool.noConfusion
    (hk true ⟨trivial, fun _ _ _ _ ↦ id, fun a v _ _ ↦ hσ a v trivial ?_⟩ trivial)
  obtain ⟨b, hb⟩ := a
  cases b
  · exact absurd rfl hb
  · exact trivial

-- Reflexivity in S5 rules out knowing falsity at any actual world.
example : ¬ Satisfiable (.know true (.static falsity) : APAL Bool Bool) :=
  fun ⟨_, _, hM, w, h⟩ ↦ h w trivial ((hM true).refl w)

end QuantifiedAnnouncementsTest
