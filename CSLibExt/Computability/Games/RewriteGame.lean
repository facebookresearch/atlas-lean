/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.StringRewriting
public import MathlibExt.GameTheory.SpragueGrundy
import Mathlib.Data.List.Zip

/-!
# Rewrite games

In a normal-play rewrite game, both players can replace the left-hand side of a rule at any
occurrence in the current word. A position with no rewrite is losing for the player to move.
We enumerate all successors and show that for length-decreasing rules the resulting game has
word length as a natural-valued rank. The outcomes agree with the Sprague–Grundy interface.

## References

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*,
  Discrete Mathematics & Theoretical Computer Science 22(4), 2020, Article 5,
  [arXiv:1902.07011v4](https://arxiv.org/abs/1902.07011v4), §1 and Definition 22.
-/

@[expose] public section

namespace Cslib.Decidability.Rewriting

open MetaMathlibExt
open MetaMathlibExt.SpragueGrundy

/-- A rewrite game on a finite alphabet has a finite rule list and no infinite sequence of
successive rewrites. Both players use the same one-step rewrite relation on words. -/
structure RewriteGame (α : Type) where
  /-- The alphabet is finite. -/
  alphabet_finite : Finite α
  /-- The finite list of rules from which both players choose. -/
  rules : List (Rule α)
  /-- Rewriting from a word to a successor is well-founded in the direction of play. -/
  terminates : WellFounded (fun next current => Step rules current next)

namespace RewriteGame

variable {α : Type}

/-- A rule list is length-decreasing if every right-hand side is shorter than its left-hand side. -/
def LengthDecreasing (rules : List (Rule α)) : Prop :=
  ∀ r ∈ rules, r.2.length < r.1.length

/-- Each application of a length-decreasing rule strictly shortens the whole word. -/
theorem length_lt_of_step {rules : List (Rule α)} (short : LengthDecreasing rules)
    {w next : List α} (h : Step rules w next) : next.length < w.length := by
  cases h with
  | @mk lhs rhs pre post hr =>
    have hlen : rhs.length < lhs.length := short (lhs, rhs) hr
    simp only [List.length_append]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left hlen _) _

/-- A finite rule list on a finite alphabet gives a rewrite game whenever every rule shortens. -/
def ofLengthDecreasing [Finite α] (rules : List (Rule α))
    (short : LengthDecreasing rules) : RewriteGame α where
  alphabet_finite := inferInstance
  rules := rules
  terminates := by
    refine Subrelation.wf ?_ (measure (List.length : List α → ℕ)).wf
    intro _ _ h
    exact length_lt_of_step short h

/-- A rewrite game is strongly terminating if every rule shortens the word. -/
def StronglyTerminating (G : RewriteGame α) : Prop := LengthDecreasing G.rules

/-- A final position is a word at which no rule can be applied. -/
def IsFinal (G : RewriteGame α) (w : List α) : Prop := ∀ next, ¬ Step G.rules w next

/-- A P-position is one whose every successor is not a P-position. This is the losing outcome
for the player to move under normal play; well-foundedness permits the recursion. -/
noncomputable def IsP (G : RewriteGame α) : List α → Prop :=
  G.terminates.fix fun w ih => ∀ next (h : Step G.rules w next), ¬ ih next h

/-- An N-position is a position that is not a P-position. -/
def IsN (G : RewriteGame α) (w : List α) : Prop := ¬ G.IsP w

/-- A P-position has only N-position successors, and conversely. -/
theorem isP_iff (G : RewriteGame α) (w : List α) :
    G.IsP w ↔ ∀ next, Step G.rules w next → G.IsN next := by
  unfold IsP IsN
  rw [WellFounded.fix_eq]
  rfl

/-- A player with no legal rewrite loses: every final position is a P-position. -/
theorem isP_of_isFinal {G : RewriteGame α} {w : List α} (h : G.IsFinal w) : G.IsP w :=
  (G.isP_iff w).2 fun next move => False.elim (h next move)

/-- Enumerate the successors for a rule list, counting each rule and occurrence separately. -/
def successorsList [DecidableEq α] (rules : List (Rule α)) (w : List α) :
    List (List α) :=
  (w.inits.zip w.tails).flatMap fun (pre, rest) =>
    (rest.inits.zip rest.tails).flatMap fun (lhs, post) =>
      rules.filterMap fun r =>
        if r.1 = lhs then some (pre ++ r.2 ++ post) else none

private theorem mem_successorsList_iff [DecidableEq α] (rules : List (Rule α))
    (w next : List α) : next ∈ successorsList rules w ↔ Step rules w next := by
  simp only [successorsList, List.mem_flatMap]
  constructor
  · rintro ⟨⟨pre, rest⟩, hpre, ⟨lhs, post⟩, hrest, hnext⟩
    obtain ⟨⟨l, r⟩, hr, he⟩ := List.mem_filterMap.mp hnext
    by_cases hl : l = lhs
    · have hout : pre ++ r ++ post = next := by simpa [hl] using he
      have hin : pre ++ l ++ post = w := by
        rw [hl, List.append_assoc, List.mem_zip_inits_tails.mp hrest,
          List.mem_zip_inits_tails.mp hpre]
      simpa only [hin, hout] using (Step.mk pre post hr)
    · simp [hl] at he
  · intro h
    cases h with
    | @mk lhs rhs pre post hr =>
      refine ⟨(pre, lhs ++ post), List.mem_zip_inits_tails.mpr (List.append_assoc _ _ _).symm, ?_⟩
      exact ⟨(lhs, post), List.mem_zip_inits_tails.mpr rfl,
        List.mem_filterMap.mpr ⟨(lhs, rhs), hr, by simp⟩⟩

/-- The finite set of possible next words for either player. Different rewrites can yield the
same word, in which case it is included just once. -/
def moves [DecidableEq α] (G : RewriteGame α) (w : List α) : Finset (List α) :=
  (successorsList G.rules w).toFinset

/-- The finite move set contains exactly the words reachable by one rule application. -/
theorem mem_moves_iff [DecidableEq α] (G : RewriteGame α) (w next : List α) :
    next ∈ G.moves w ↔ Step G.rules w next := by
  simpa only [moves, List.mem_toFinset] using mem_successorsList_iff G.rules w next

/-- A strongly terminating rewrite game, started at `start`, is an impartial game with word
length as rank and the same one-step successors. -/
def toImpartialGame [DecidableEq α] (G : RewriteGame α) (h : G.StronglyTerminating)
    (start : List α) : ImpartialGame where
  Pos := List α
  eqDec := inferInstance
  moves := G.moves
  rank := List.length
  rank_lt := fun w next hm => length_lt_of_step h ((G.mem_moves_iff w next).1 hm)
  start := start

/-- The conversion of a strongly terminating rewrite game preserves P-positions at every word. -/
theorem isP_toImpartialGame_iff [DecidableEq α] (G : RewriteGame α)
    (h : G.StronglyTerminating) (start w : List α) :
    IsP (G := G) w ↔ SpragueGrundy.IsP (G.toImpartialGame h start) w := by
  refine G.terminates.induction
    (C := fun pos => G.IsP pos ↔ SpragueGrundy.IsP (G.toImpartialGame h start) pos) w ?_
  intro pos ih
  have moveCriterion : SpragueGrundy.IsP (G.toImpartialGame h start) pos ↔
      ∀ next : List α, next ∈ G.moves pos → ¬ SpragueGrundy.IsP (G.toImpartialGame h start) next :=
    SpragueGrundy.isP_iff (G.toImpartialGame h start) pos
  refine (G.isP_iff pos).trans (Iff.trans ?_ moveCriterion.symm)
  constructor
  · intro hp next hm hp'
    have hs : Step G.rules pos next := (G.mem_moves_iff pos next).1 hm
    exact hp next hs ((ih next hs).2 hp')
  · intro hp next hs hp'
    exact hp next ((G.mem_moves_iff pos next).2 hs) ((ih next hs).1 hp')

end RewriteGame
end Cslib.Decidability.Rewriting
