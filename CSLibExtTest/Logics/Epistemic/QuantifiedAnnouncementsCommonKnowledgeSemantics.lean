/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Epistemic.QuantifiedAnnouncementsCommonKnowledgeSemantics
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic

/-!
# Tests for the semantics of quantified public announcement logics with common knowledge

On the two-agent coin model `Cslib.Epistemic.muddy`, where agent `0` sees the coin and agent `1`
does not, with `p` the atom "the coin is heads", at the heads world:
* agent `1` does not know `p`, but knows it after `p` is announced;
* so `[!]¬K₁ p` is false: some true announcement falsifies `¬K₁ p`;
* `[⟨{0}⟩]¬K₁ p` is false: agent `0` announces `p`, which it knows, and whatever agent `1`
  announces together with it, agent `1` knows `p` afterwards.

In every model, the group announcement of the empty group is the tautology announcement: `[∅]φ`
holds exactly when `φ` does; and a formula without quantifiers is true exactly when its
translation into PALC is. Finally, `p` is satisfiable, while `p ∧ ¬p` and `[!]K₀ p ∧ ¬p` are not:
in an S5 model, announcing a tautology changes nothing, and knowledge is truthful.
-/

namespace CSLibExtTest.Logics.Epistemic.QuantifiedAnnouncementsCommonKnowledgeSemantics

open Cslib.Epistemic (Model SatAt muddy)
open Cslib.Logic.QuantifiedAnnouncementsCommonKnowledgeWanted

-- The semantics, for one atom and two agents.
private abbrev S := announcementSemantics Unit (Fin 2)

-- The atom "the coin is heads".
private abbrev p : Cslib.Epistemic.Formula Unit (Fin 2) := .atom ()

/-! ## Announcements on the coin model -/

-- Agent `1` does not know that the coin is heads,
example : ¬ S.satisfies muddy (fun _ => True) true (.know 1 (.palc p) : APALC Unit (Fin 2)) := by
  rw [S.know_spec]
  intro h
  have hfalse := h false trivial trivial
  rw [S.palc_agrees] at hfalse
  exact Bool.false_ne_true hfalse

-- but knows it after it is announced.
example : S.satisfies muddy (fun _ => True) true
    (.announce (.palc p) (.know 1 (.palc p)) : APALC Unit (Fin 2)) := by
  rw [S.announce_spec]
  intro _
  rw [S.know_spec]
  rintro t ⟨-, ht⟩ -
  rw [S.palc_agrees] at ht ⊢
  exact ht

-- So not every true announcement keeps agent `1` ignorant of `p`: announcing `p` informs it.
example : ¬ S.satisfies muddy (fun _ => True) true
    (.arbitrary rfl (.neg (.know 1 (.palc p))) : APALC Unit (Fin 2)) := by
  rw [S.arbitrary_spec]
  intro h
  have h' := h p rfl
  rw [S.neg_spec, S.know_spec] at h'
  apply h'
  rintro t ⟨-, ht⟩ -
  rw [S.palc_agrees]
  exact ht

-- Agent `0` knows `p` at heads, so it can announce it; whatever agent `1` announces together with
-- it, the announcement leaves only the heads world, where agent `1` knows `p`.
example : ¬ S.satisfies muddy (fun _ => True) true
    (.coalition rfl {0} (.neg (.know 1 (.palc p))) : CALC Unit (Fin 2)) := by
  rw [S.coalition_spec]
  intro h
  obtain ⟨σ, hσ⟩ := h fun _ => p
  have h0 : Profile.Holds (G := {0}) (fun _ => p) muddy (fun _ => True) true := by
    rintro ⟨a, ha⟩ t - hrel
    rw [Set.mem_singleton_iff] at ha
    subst ha
    revert hrel
    cases t <;> simp [muddy, SatAt]
  obtain ⟨-, hafter⟩ := hσ h0
  rw [S.neg_spec, S.know_spec] at hafter
  apply hafter
  rintro t ⟨-, ht, -⟩ -
  rw [S.palc_agrees]
  exact ht ⟨0, rfl⟩ t trivial (by change (if (0 : Fin 2) = 0 then t = t else True); simp)

/-! ## Facts in every model -/

-- The group announcement of the empty group is the tautology announcement.
example {World : Type} (M : Model World Unit (Fin 2)) (D : World → Prop) (s : World)
    (φ : GALC Unit (Fin 2)) : S.satisfies M D s (.group rfl ∅ φ) ↔ S.satisfies M D s φ := by
  rw [S.group_spec]
  have hdom : ∀ ρ : Profile Unit (Fin 2) ∅, (fun t => D t ∧ ρ.Holds M D t) = D := fun ρ => by
    funext t
    exact propext ⟨And.left, fun h => ⟨h, S.empty_profile M D t ρ⟩⟩
  constructor
  · intro h
    have h' := h (fun a => absurd a.2 (Set.notMem_empty _)) (S.empty_profile M D s _)
    rwa [hdom] at h'
  · intro h ρ _
    rwa [hdom]

-- A formula without quantifiers is true exactly when its translation into PALC is.
example {World : Type} (M : Model World Unit (Fin 2)) (D : World → Prop) (s : World) :
    S.satisfies M D s (.neg (.know 0 (.palc p)) : GALC Unit (Fin 2)) ↔
      SatAt M D (Cslib.Epistemic.Formula.not (.know 0 p)) s :=
  S.palc_fragment M D s _ _ rfl

/-! ## Satisfiability -/

-- The coin model is an S5 model.
private theorem muddy_isS5 : muddy.IsS5 := fun a => by
  by_cases ha : a = 0
  · have hrel : muddy.rel a = fun w v => w = v := by
      funext w v
      simp [muddy, ha]
    rw [hrel]
    exact ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  · have hrel : muddy.rel a = fun _ _ => True := by
      funext w v
      simp [muddy, ha]
    rw [hrel]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

-- `p` is satisfiable, at the heads world of the coin model,
example : S.satisfiable (.palc p : APALC Unit (Fin 2)) := by
  rw [S.satisfiable_spec]
  refine ⟨Bool, muddy, (isS5_iff_isEquiv muddy).1 muddy_isS5, true, ?_⟩
  rw [S.palc_agrees]
  rfl

-- while `p ∧ ¬p` is not,
example : ¬ S.satisfiable (.and (.palc p) (.neg (.palc p)) : APALC Unit (Fin 2)) := by
  rw [S.satisfiable_spec]
  rintro ⟨World, M, -, s, h⟩
  rw [S.and_spec, S.neg_spec] at h
  exact h.2 h.1

-- and neither is `[!]K₀ p ∧ ¬p`: after the true announcement of a tautology, agent `0` would know
-- `p`, so `p` would hold.
example : ¬ S.satisfiable
    (.and (.arbitrary rfl (.know 0 (.palc p))) (.neg (.palc p)) : APALC Unit (Fin 2)) := by
  rw [S.satisfiable_spec]
  rintro ⟨World, M, hM, s, h⟩
  rw [S.and_spec, S.neg_spec, S.arbitrary_spec] at h
  obtain ⟨hall, hnp⟩ := h
  have hk := hall (.imp .bot .bot) fun h => h
  rw [S.know_spec] at hk
  have := hM 0
  have hs := hk s ⟨trivial, fun h => h⟩ (refl_of (M.rel 0) s)
  apply hnp
  rw [S.palc_agrees] at hs ⊢
  exact hs

end CSLibExtTest.Logics.Epistemic.QuantifiedAnnouncementsCommonKnowledgeSemantics
