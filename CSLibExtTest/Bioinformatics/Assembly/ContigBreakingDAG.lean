/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Bioinformatics.Assembly.ContigBreakingDAG

/-! # Tests for sufficient breaking sets -/

namespace Cslib.Bioinformatics.Assembly.ContigBreaking.Tests

private abbrev emptyG : Digraph (Fin 0) := ⊥

private def emptyN : Network emptyG where
  rank v := v.elim0
  rising := fun {a} ↦ a.elim0
  atSource v := v.elim0
  atSink v := v.elim0
  balance v := v.elim0

private theorem empty_has_a_cover : Nonempty (Cover emptyG) := exists_cover emptyN

private theorem empty_cover_has_no_words (C : Cover emptyG) : C.paths = ∅ := by
  ext w
  refine ⟨fun h ↦ ?_, False.elim⟩
  have len := (C.valid _ h).1
  cases w with
  | nil => simp at len
  | cons x => exact x.elim0

private theorem empty_optimum : Sufficient (∅ : Finset (Edge emptyG)) :=
  (sufficient_iff_branchCut emptyN _).2 fun v ↦ v.elim0

-- Two sources, a central vertex, and two sinks. There are two incompatible wirings.
private abbrev bow : Digraph (Fin 5) := Digraph.mk' fun a b ↦
  (a < 2 && b == 2) || (a == 2 && 2 < b)

private def bowN : Network bow where
  rank x := Fintype.card_fin 5 ▸ x
  rising := by decide
  atSource := by simp only [Source, Nat.card_eq_fintype_card]; decide
  atSink := by simp only [Sink, Nat.card_eq_fintype_card]; decide
  balance := by simp only [Source, Sink, Nat.card_eq_fintype_card]; decide

private def cutIn : Finset (Edge bow) := Finset.univ.filter fun e ↦ e.val.2 = 2

private theorem both_incoming_suffice : Sufficient cutIn := by
  apply (sufficient_iff_branchCut bowN _).2
  unfold BranchCut
  simp only [Nat.card_eq_fintype_card]
  decide

private theorem no_cut_is_insufficient : ¬Sufficient (∅ : Finset (Edge bow)) := by
  rw [sufficient_iff_branchCut bowN]
  unfold BranchCut
  simp only [Nat.card_eq_fintype_card]
  decide

private abbrev leftIn : Edge bow := ⟨(0, 2), by decide⟩
private abbrev leftOut : Edge bow := ⟨(2, 3), by decide⟩

-- Cutting one edge on either side is not the same as cutting one whole side.
private theorem mixed_cut_is_insufficient : ¬Sufficient ({leftIn, leftOut} : Finset (Edge bow)) := by
  rw [sufficient_iff_branchCut bowN]
  unfold BranchCut
  simp only [Nat.card_eq_fintype_card]
  decide

private theorem incoming_cost : cutIn.card = 2 := by decide

private abbrev chainG : Digraph (Fin 3) := Digraph.mk' fun a b ↦ b.val == a.val + 1

private def chainPaths : Cover chainG where
  paths := {([0, 1, 2] : List (Fin 3))}
  valid := by
    rintro _ rfl
    simp [List.isChain_cons_cons, Source, Sink]
    decide
  partition := by
    intro a b e
    have eq : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
      revert e; decide +revert
    rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨([], [2]), rfl, ?_⟩
      rintro ⟨p, t⟩ h
      change p ++ 0 :: 1 :: t = [0, 1, 2] at h
      have hp := congrArg List.length h
      cases p with
      | nil => simpa using h
      | cons x xs =>
        cases xs with
        | nil => simp at h
        | cons y ys => simp at hp; omega
    · refine ⟨([0], []), rfl, ?_⟩
      rintro ⟨p, t⟩ h
      change p ++ 1 :: 2 :: t = [0, 1, 2] at h
      have hp := congrArg List.length h
      cases p with
      | nil => simp at h
      | cons x xs =>
        cases xs with
        | nil => simpa using h
        | cons y ys => simp at hp; omega

private abbrev allChain : Finset (Edge chainG) :=
  {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩}

private theorem middle_singleton : Fragment chainPaths allChain [1] := by
  refine ⟨by decide, .singleton _, [0], [2], rfl, ?_, ?_⟩
  · intro q a h hc
    have e : a = 0 := by simpa using congrArg List.getLast? h.symm
    subst a
    exact (List.isChain_pair.mp hc).choose_spec (by simp [allChain])
  · intro b u h hc
    have e : b = 2 := by simpa using congrArg List.head? h.symm
    subst b
    exact (List.isChain_pair.mp hc).choose_spec (by simp [allChain])

private theorem uncut_chain_is_one_piece : Fragment chainPaths ∅ [0, 1, 2] := by
  refine ⟨by decide, .cons_cons ⟨by decide, by simp⟩ (.cons_cons ⟨by decide, by simp⟩ (.singleton _)),
    [], [], rfl, by simp, by simp⟩

private theorem cut_chain_has_no_intact_pair : ¬Fragment chainPaths allChain [0, 1] :=
  fun h ↦ (List.isChain_pair.mp h.2.1).choose_spec (by simp [allChain])

end Cslib.Bioinformatics.Assembly.ContigBreaking.Tests
