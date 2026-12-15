/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostBodyEnds
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClausePaths
import Mathlib.Tactic.FinCases

/-!
# The endpoint pairing outside the apex network

A path that leaves an apex port either returns to an apex port through a single variable join,
or enters an open side of a clause. In the latter case it follows the uncut corners to the
other open side, then returns to the apex through that side's variable join. Satisfiability
ensures that each clause has an open corner. The endpoint map is an involution with no fixed
points and thus supplies the input pairing to the apex routing construction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- The open corners of one clause under the chosen variable states. -/
def openedCorners (state : φ.UsedVariable → Bool) (c : Fin φ.length) : Fin 3 → Bool :=
  fun j => decide (state (φ.variableOf (c, j)) = (φ.literalAt (c, j)).2)

/-- A triangular formula's states open at least one corner of every clause. -/
def OpensEveryClause (state : φ.UsedVariable → Bool) : Prop :=
  ∀ c : Fin φ.length, (List.finRange 3).any (φ.openedCorners state c) = true

/-- A satisfying assignment yields states opening every clause. -/
theorem opensEveryClause_of_satisfies (a : Fin n → Bool) (ha : ∀ t ∈ φ, t.Satisfies a) :
    φ.OpensEveryClause (fun v => a v.val) := by
  intro c
  obtain ⟨j, hj⟩ := ha _ (List.get_mem φ c)
  exact List.any_eq_true.mpr ⟨j, List.mem_finRange _, decide_eq_true hj⟩

private theorem externalMate_reverse (state : φ.UsedVariable → Bool) {a b : φ.ExternalEnd}
    (h : φ.externalMate state a = b) : φ.externalMate state b = a := by
  rw [← h, φ.externalMate_involutive state]

private theorem externalMate_corner_of_false (state : φ.UsedVariable → Bool) (q : φ.Corner)
    (s : Fin 2) (hf : state (φ.variableOf q) ≠ (φ.literalAt q).2) :
    φ.externalMate state (.inl (q, s)) = .inl (q, s.rev) := by
  have h := (φ.externalMate_corner_pair_iff state q).mpr hf
  fin_cases s
  · exact h
  · exact φ.externalMate_reverse state h

/-- Any clause side paired to an apex port is at an open corner. -/
theorem openedCorner_of_apexMate (state : φ.UsedVariable → Bool) {c : Fin φ.length}
    {s : TriangleSide} {a : φ.ApexPort}
    (h : φ.externalMate state (.inr a) = .inl ((c, s.1), s.2)) :
    φ.openedCorners state c s.1 = true := by
  apply decide_eq_true
  by_contra hf
  have he := φ.externalMate_corner_of_false state (c, s.1) s.2 hf
  exact Sum.inl_ne_inr (he.symm.trans (φ.externalMate_reverse state h))

/-- Two apex ports are the ends of a path in the body, either through a single variable join
or through a variable join, the uncut part of one clause, and another variable join. -/
inductive BodyConnects (state : φ.UsedVariable → Bool) : φ.ApexPort → φ.ApexPort → Prop
  | throughRing {a b} (h : φ.externalMate state (.inr a) = .inr b) :
      BodyConnects state a b
  | throughClause {a b} (c : Fin φ.length) (s : TriangleSide)
      (hopen : φ.openedCorners state c s.1 = true)
      (first : φ.externalMate state (.inr a) = .inl ((c, s.1), s.2))
      (second : let t := openSideMate (φ.openedCorners state c) s
        φ.externalMate state (.inl ((c, t.1), t.2)) = .inr b) : BodyConnects state a b

/-- Follow the body path starting at a port. The default branch is unreachable when the states
open at least one corner of every clause. -/
noncomputable def bodyPartner (state : φ.UsedVariable → Bool) (a : φ.ApexPort) : φ.ApexPort :=
  match φ.externalMate state (.inr a) with
  | .inr b => b
  | .inl (q, s) =>
    let t := openSideMate (φ.openedCorners state q.1) (q.2, s)
    match φ.externalMate state (.inl ((q.1, t.1), t.2)) with
    | .inr b => b
    | .inl _ => a

private theorem BodyConnects.eq_bodyPartner {state : φ.UsedVariable → Bool} {a b : φ.ApexPort}
    (h : φ.BodyConnects state a b) : φ.bodyPartner state a = b := by
  cases h with
  | throughRing he => simp [bodyPartner, he]
  | throughClause c s _ he hf =>
    unfold bodyPartner
    rw [he]
    exact congrArg (fun x : φ.ExternalEnd => match x with | .inr b => b | .inl _ => a) hf

/-- Every apex port has a body path when the states open every clause. -/
theorem bodyConnects_bodyPartner (state : φ.UsedVariable → Bool) (hs : φ.OpensEveryClause state)
    (a : φ.ApexPort) : φ.BodyConnects state a (φ.bodyPartner state a) := by
  suffices h : ∃ b, φ.BodyConnects state a b by
    obtain ⟨b, hb⟩ := h
    rw [hb.eq_bodyPartner φ]
    exact hb
  cases he : φ.externalMate state (.inr a) with
  | inr b => exact ⟨b, .throughRing he⟩
  | inl q =>
    obtain ⟨⟨c, j⟩, s⟩ := q
    let r : TriangleSide := (j, s)
    let q := openSideMate (φ.openedCorners state c) r
    have hopen := φ.openedCorner_of_apexMate (s := r) state he
    have hother := (openSideMate_properties _ (hs c) r hopen).1
    obtain ⟨b, hb⟩ := φ.externalMate_corner_of_true state (c, q.1) q.2 (of_decide_eq_true hother)
    exact ⟨b, .throughClause c r hopen he hb⟩

/-- Reversing a body path gives the same connection in the other direction. -/
theorem BodyConnects.symm {state : φ.UsedVariable → Bool} (hs : φ.OpensEveryClause state)
    {a b : φ.ApexPort} (h : φ.BodyConnects state a b) : φ.BodyConnects state b a := by
  cases h with
  | throughRing he => exact .throughRing (φ.externalMate_reverse state he)
  | throughClause c s ho he hf =>
    let t := openSideMate (φ.openedCorners state c) s
    obtain ⟨hto, -, -, ht⟩ := openSideMate_properties _ (hs c) s ho
    have hfirst := φ.externalMate_reverse state hf
    have hsecond := φ.externalMate_reverse state he
    refine .throughClause c t hto hfirst ?_
    dsimp only
    rwa [ht]

/-- A body path cannot return to the same port from which it starts. -/
theorem BodyConnects.ne {state : φ.UsedVariable → Bool} (hs : φ.OpensEveryClause state)
    {a b : φ.ApexPort} (h : φ.BodyConnects state a b) : a ≠ b := by
  intro hab
  subst b
  cases h with
  | throughRing he => exact φ.externalMate_ne_self state _ he
  | throughClause c s ho he hf =>
    let t := openSideMate (φ.openedCorners state c) s
    have ht := (openSideMate_properties _ (hs c) s ho).2.2.1
    have hreverse := φ.externalMate_reverse state hf
    have hjoin : ((c, t.1), t.2) = ((c, s.1), s.2) := Sum.inl.inj (hreverse.symm.trans he)
    have hcorner := congrArg (fun x : φ.Corner × Fin 2 => x.1.2) hjoin
    have hside := congrArg (fun x : φ.Corner × Fin 2 => x.2) hjoin
    exact ht (Prod.ext hcorner hside)

/-- The body path endpoint map is a complete pairing of the apex ports. -/
theorem bodyPartner_involutive (state : φ.UsedVariable → Bool) (hs : φ.OpensEveryClause state) :
    Function.Involutive (φ.bodyPartner state) := by
  intro a
  exact (φ.bodyConnects_bodyPartner state hs a).symm φ hs |>.eq_bodyPartner φ

/-- The two ends of a body path give different apex ports. -/
theorem bodyPartner_ne_self (state : φ.UsedVariable → Bool) (hs : φ.OpensEveryClause state)
    (a : φ.ApexPort) : φ.bodyPartner state a ≠ a :=
  ((φ.bodyConnects_bodyPartner state hs a).ne φ hs).symm

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
