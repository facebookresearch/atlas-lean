/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KemenyScoreDefs
public import MathlibExt.Data.List.PairPenalty

/-!
# Directed disagreement penalties from ranking ballots

Placing `x` before `y` disagrees with a ballot exactly when it ranks `y` before `x`.
The orientation is significant: the existing inversion set records the pair in the
ballot's order, not in the consensus order. On complete ballots, the total directed
pair penalty agrees exactly with the sum of the repository's inversion counts.
-/

public section
namespace Cslib.Algorithms.Lean.Kemeny
open Finset List.PairPenalty Online.ListUpdate

/-- **Penalty from one complete strict ballot for putting `x` ahead of `y`.** On a raw list
this compares the first occurrence positions: an absent candidate gets index `v.length`.
It is a voter preference tally on in-range candidates of a valid ballot, not a ballot validator.

Source: `Online.ListUpdate.invSet`, with coordinates oriented in ballot order. -/
@[expose] def against (v : List ℕ) (x y : ℕ) : ℕ := if v.idxOf y < v.idxOf x then 1 else 0

/-- **Directed disagreement count accumulated over the voter list.** Repeated ballots
are counted with their multiplicities; the input is not converted to a set of votes.

Source: Wikipedia, *Kemeny method*, “Description”, on the pairwise tally and Kendall tau
objective, https://en.wikipedia.org/wiki/Kemeny%E2%80%93Young_method. -/
@[expose] def penalty (votes : List (List ℕ)) (x y : ℕ) := (votes.map (fun v => against v x y)).sum

private def discord (v : List ℕ) : List ℕ → Finset (ℕ × ℕ)
  | [] => ∅
  | x::xs =>
    ((xs.toFinset.filter (fun y => v.idxOf y < v.idxOf x)).image (fun y => (y,x))) ∪ discord v xs

private theorem mem_discord (v l : List ℕ) (a b : ℕ) (nd : l.Nodup) :
    (a,b) ∈ discord v l ↔ a ∈ l ∧ b ∈ l ∧ v.idxOf a < v.idxOf b ∧ l.idxOf b < l.idxOf a := by
  induction l with
  | nil => simp [discord]
  | cons x xs ih =>
    obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd
    simp only [discord,mem_union,mem_image,mem_filter,List.mem_toFinset,Prod.mk.injEq,ih sub]
    by_cases ha : x = a <;> by_cases hb : x = b
    · subst a; subst b; simp
    · subst a; simp [fresh,hb,List.idxOf_cons_ne _ hb]
    · subst b; simp [fresh,List.idxOf_cons_ne _ ha,Ne.symm ha]
    · simp [hb,Ne.symm ha,Ne.symm hb,List.idxOf_cons_ne _ ha,List.idxOf_cons_ne _ hb]

private theorem incoming (v : List ℕ) (x : ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    (xs.toFinset.filter (fun y => v.idxOf y < v.idxOf x)).card = (xs.map (against v x)).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd; have small := ih sub
    have outside : y ∉ ys.toFinset.filter (fun z => v.idxOf z < v.idxOf x) := by simp [fresh]
    by_cases cmp : v.idxOf y < v.idxOf x <;>
      simp [Finset.filter_insert,against,cmp,outside,small,Nat.add_comm]

private theorem discord_card (v l : List ℕ) (nd : l.Nodup) :
    (discord v l).card = total (against v) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd
    have sep : Disjoint
        ((xs.toFinset.filter (fun y => v.idxOf y < v.idxOf x)).image (fun y => (y,x)))
        (discord v xs) := by
      apply disjoint_left.mpr; rintro ⟨a,b⟩ m hm; obtain ⟨_,_,eq⟩ := mem_image.mp m
      exact fresh ((Prod.mk.inj eq).2.symm ▸ ((mem_discord v xs a b sub).mp hm).2.1)
    rw [discord,card_union_of_disjoint sep,
      card_image_of_injective _ (fun _ _ eq => Prod.mk.inj eq |>.1),ih sub,total]
    rw [incoming _ _ _ sub]

/-- **One ballot's oriented pair objective is the existing inversion distance.**
The candidate ranking has no repetitions, and its permutation witness guarantees both
that every pair in the consensus appears in the ballot and conversely.

Source: `Online.ListUpdate.invSet` and `inv`; split by the first consensus position. -/
theorem total_against {v l : List ℕ} (nd : l.Nodup) (perm : l.Perm v) :
    total (against v) l = inv v l := by
  rw [← discord_card v l nd]; unfold inv; congr 1; ext ⟨a,b⟩; rw [mem_discord v l a b nd]
  constructor
  · rintro ⟨ma,mb,lt,rev⟩; exact mem_invSet (perm.mem_iff.mp ma) (perm.mem_iff.mp mb) lt rev
  · intro m; obtain ⟨ma,mb,lt,rev⟩ := mem_of_mem_invSet m
    exact ⟨perm.mem_iff.mpr ma,perm.mem_iff.mpr mb,lt,rev⟩

/-- **The profile objective equals the exact score used by `KemenyScoreFeasible`.**
This is a total Kendall distance, not the number of majority contests lost, and not a
score formed from mean candidate positions.

Source: repository `KemenyScoreDefs.KemenyScoreFeasible` and the preceding ballot identity. -/
theorem penalty_eq_score (votes : List (List ℕ)) (l : List ℕ) (nd : l.Nodup)
    (h : ∀ v ∈ votes, l.Perm v) : total (penalty votes) l = (votes.map (fun v => inv v l)).sum := by
  unfold penalty; rw [total_sum]; congr 1
  exact List.map_congr_left (fun v m => total_against nd (h v m))

end Cslib.Algorithms.Lean.Kemeny
