/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic

/-! # Deterministic sharing of auxiliary right-chain tails -/

@[expose] public section
namespace RuleTails

/-- **A rule body needs a helper for each proper suffix with at least two symbols.**
The list is in decreasing order of suffix length. Here original symbols may themselves
represent terminals or nonterminals; they are not identified with the new helpers.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, stage 1, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text splits
long production bodies into right chains. Defined here. -/
def tails {A : Type*} : List A → List (List A)
  | _a::b::c::s => (b::c::s)::tails (b::c::s) | _ => []

/-- **A collection's shared keys are its distinct required helper expansions.**
Separate occurrences from the same or different original rules can request the same key.
A key names its literal sequence of original symbols, not its generated terminal language.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, stage 1, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text splits
long production bodies into right chains. Defined here. -/
def keys {A : Type*} [DecidableEq A] (rs : List (List A)) := (rs.flatMap tails).toFinset

/-- **A helper emits two symbols or emits one symbol followed by a shorter helper.**
The supplied dictionary must contain each referenced suffix. The recursion reports none
for bodies too short for a helper and for missing entries.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, stage 1, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text splits
long production bodies into right chains. Defined here. -/
def expand {A : Type*} [DecidableEq A] (S : Finset (List A)) : List A → Option (List A)
  | a::b::s => if a::b::s ∈ S then match s with
      | [] => some [a,b] | c::t => (expand S (b::c::t)).map (a::·)
    else none
  | _ => none

/-- **The distinct proper tails give the exact minimum number of deterministic suffix helpers.**
The dictionary expands every required tail correctly. Any other collection of named
helpers, each having a single literal expansion, must contain at least this many names
if it represents every requested suffix. With private names per occurrence the count
instead sums the excess of each body length over two, truncated at zero. The minimum
is only within the stated right-chain representation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, stage 1, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text splits
long production bodies into right chains. Proved here. -/
theorem minimum {A : Type*} [DecidableEq A] (rs : List (List A)) :
    (∀ t ∈ keys rs, expand (keys rs) t=some t) ∧
    (rs.flatMap tails).length=((rs.map (fun s => s.length-2)).sum) ∧
    (keys rs).card≤(rs.flatMap tails).length ∧
    ∀ {I : Type} (ids : Finset I) (val : I → List A),
      (∀ s ∈ rs, ∀ t ∈ tails s, ∃ i ∈ ids, val i=t) → (keys rs).card ≤ ids.card := by
  have count (s : List A) : (tails s).length=s.length-2 := by
    induction s using tails.induct with
    | case1 a b c s ih => simp only [tails,List.length_cons] at ih ⊢; omega
    | case2 s h => cases s with
      | nil => rfl
      | cons a s => cases s with
        | nil => rfl
        | cons b s => cases s with | nil => rfl | cons c s => exact (h a b c s rfl).elim
  have work (s : List A) (sub : ∀ t ∈ tails s, t ∈ keys rs) :
      ∀ t ∈ tails s, expand (keys rs) t=some t := by
    induction s using tails.induct with
    | case1 a b c s ih =>
      have head := sub _ List.mem_cons_self
      have child := ih (fun t ht => sub _ (List.mem_cons_of_mem _ ht))
      intro t ht; rcases List.mem_cons.mp ht with rfl|rest
      · cases s with
        | nil => simp [expand,head]
        | cons d s => simp [expand,head,child _ List.mem_cons_self]
      · exact child _ rest
    | case2 a => simp [tails] at *
  refine ⟨?_,by simp [List.length_flatMap,count],List.toFinset_card_le _,?_⟩
  · intro t h; obtain ⟨s,hs,tin⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    exact work s (fun u hu => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s,hs,hu⟩)) t tin
  · intro I ids val rep; classical
    apply le_trans (Finset.card_le_card (t:=ids.image val) ?_) Finset.card_image_le
    intro t h; obtain ⟨s,hs,tin⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    exact Finset.mem_image.mpr (rep s hs t tin)

end RuleTails
