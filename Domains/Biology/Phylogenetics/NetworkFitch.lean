/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.EdgeSumParsimony
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fitch's two network passes

A child contributes a local change when the proposed parent state is absent from its set.
Minimizing the number of such children gives exactly the intersection/union rule at a binary
vertex. The post-order score counts every vertex's increment once, not every visit along a
root-to-leaf path. Pre-order resolution may incur an extra change at a second incoming edge.
-/

@[expose] public section

namespace Phylogenetics.EdgeSumParsimony
namespace Network

section Combine
variable {S : Type*} [DecidableEq S]

/-- The number of child state sets in the multiset `M` that do not contain state `i`, with
multiplicity: two distinct children carrying the same set contribute separately.

Sources: Derived here from Kannan and Wheeler (2012), Algorithm 3, step 4. -/
def missedChildren (M : Multiset (Finset S)) (i : S) : ℕ :=
  (M.map (fun A => if i ∈ A then 0 else 1)).sum

variable [Fintype S] [Nonempty S]

/-- On a finite nonempty alphabet, return the states missing from the fewest child sets and
that minimum count. For one child this passes its nonempty set unchanged with increment zero;
for two nonempty sets it returns their nonempty intersection with zero or their union with one.

Sources: Kannan and Wheeler (2012), Algorithm 3, step 4; minimum-count formulation derived here. -/
noncomputable def fitchCombine (M : Multiset (Finset S)) : Finset S × ℕ :=
  let f := missedChildren M
  let m := f (Finite.exists_min f).choose
  (Finset.univ.filter (fun i => f i = m), m)

private theorem combine_nonempty (M : Multiset (Finset S)) : (fitchCombine M).1.Nonempty :=
  ⟨(Finite.exists_min (missedChildren M)).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma increment_eq_missed {M : Multiset (Finset S)} {i : S} (h : i ∈ (fitchCombine M).1) :
    (fitchCombine M).2 = missedChildren M i := (Finset.mem_filter.mp h).2.symm

private theorem combine_eq (M : Multiset (Finset S)) (T : Finset S) (n : ℕ) (hT : T.Nonempty)
    (lower : ∀ i, n ≤ missedChildren M i) (mem : ∀ i, missedChildren M i = n ↔ i ∈ T) :
    fitchCombine M = (T, n) := by
  obtain ⟨j, hj⟩ := hT
  let a := (Finite.exists_min (missedChildren M)).choose
  have ha : missedChildren M a = n := le_antisymm
    (((Finite.exists_min (missedChildren M)).choose_spec j).trans_eq ((mem j).mpr hj)) (lower a)
  change (Finset.univ.filter (fun i => missedChildren M i = missedChildren M a), _) = _
  rw [ha]
  congr 1
  ext i
  simp [mem]

/-- At a vertex with a single nonempty child set `A`, Algorithm 3 returns `A` and counts no
change. The alphabet is finite and nonempty.

Sources: Kannan and Wheeler (2012), Algorithm 3, unary case. -/
theorem fitchCombine_unary (A : Finset S) (hA : A.Nonempty) :
    fitchCombine ({A} : Multiset _) = (A, 0) := by
  apply combine_eq _ _ _ hA (fun _ => Nat.zero_le _)
  intro i
  by_cases hi : i ∈ A <;> simp [missedChildren, hi]

/-- At a vertex with two child sets whose union is nonempty on a finite nonempty alphabet, take the
intersection with increment zero if nonempty, otherwise the union with increment one.

Sources: Kannan and Wheeler (2012), Algorithm 3, binary case. -/
theorem fitchCombine_binary (A B : Finset S) (hab : (A ∪ B).Nonempty) :
    fitchCombine ({A} + {B} : Multiset _) =
      if (A ∩ B).Nonempty then (A ∩ B, 0) else (A ∪ B, 1) := by
  by_cases h : (A ∩ B).Nonempty
  · rw [ite_eq_left h]
    apply combine_eq _ _ _ h (fun _ => Nat.zero_le _)
    intro i
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [missedChildren, ha, hb]
  · rw [ite_eq_right h]
    apply combine_eq _ _ _ hab
    · intro i
      have hn : ¬ (i ∈ A ∧ i ∈ B) := fun hi => h ⟨i, Finset.mem_inter.mpr hi⟩
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [missedChildren]
    · intro i
      have hn : ¬ (i ∈ A ∧ i ∈ B) := fun hi => h ⟨i, Finset.mem_inter.mpr hi⟩
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [missedChildren]

end Combine

variable {V S : Type*} [Fintype V] [DecidableEq V] (N : Network V)
variable [Fintype S] [Nonempty S] [DecidableEq S] (χ : {v // N.IsLeaf v} → S)

/-- Algorithm 3, bottom-up: a leaf has its observed singleton and increment zero. Otherwise
combine the sets of *all* its children (along either kind of edge). The second component is the
local increment, not a sum over descendants. The finite nonempty alphabet has decidable
equality. At higher outdegree the same definition minimizes the number of missing child sets.

Sources: Kannan and Wheeler (2012), Algorithm 3, steps 2–5 (unary and binary networks). -/
noncomputable def fitchPost (v : Option V) : Finset S × ℕ := by
  classical
  exact if h : N.IsLeaf v then ({χ ⟨v, h⟩}, 0) else fitchCombine
    ((Finset.univ.val.map fun w : {w // N.parent w = v} => (fitchPost (some w.val)).1) +
      (Finset.univ.val.map fun r : {r : N.retic // N.other r = v} =>
        (fitchPost (some r.val.val)).1))
termination_by (N.rank v).rev.val
decreasing_by
  · exact Fin.rev_lt_rev.mpr ((congrArg N.rank w.property).symm.trans_lt (N.parent_lt w.val))
  · exact Fin.rev_lt_rev.mpr ((congrArg N.rank r.property).symm.trans_lt (N.other_lt r.val))

/-- Each post-order candidate set is nonempty on a finite nonempty alphabet: a leaf has an
observed state, and a minimum is attained at every internal vertex.

Sources: Kannan and Wheeler (2012), Algorithms 3–4; nonemptiness derived here. -/
theorem post_nonempty (v : Option V) : (N.fitchPost χ v).1.Nonempty := by
  rw [fitchPost]
  split
  · exact Finset.singleton_nonempty _
  · exact combine_nonempty _

/-- Algorithm 4, pre-order: choose a root state in its post-order set; retain the designated
parent's state if it belongs to the child's set, otherwise choose any member of that set.
Thus a reticulation is assigned once, including if its sibling is also reticulate. The
alphabet is finite and nonempty and `χ` gives the leaf observations.

Sources: Kannan and Wheeler (2012), Algorithm 4, step 2. -/
noncomputable def fitchAssign : (v : Option V) → {i // i ∈ (N.fitchPost χ v).1}
  | none => ⟨(N.post_nonempty χ none).choose, (N.post_nonempty χ none).choose_spec⟩
  | some w =>
    let i := (fitchAssign (N.parent w)).val
    if h : i ∈ (N.fitchPost χ (some w)).1 then ⟨i, h⟩ else
      ⟨(N.post_nonempty χ (some w)).choose, (N.post_nonempty χ (some w)).choose_spec⟩
termination_by v => (N.rank v).val
decreasing_by exact N.parent_lt w

/-- The pre-order choices form an extension of `χ`: every selected state belongs to its
vertex's post-order set, and the set at an original leaf is its observed singleton.

Sources: Kannan and Wheeler (2012), Algorithm 4, steps 2 and 4. -/
noncomputable def fitchExtension (v : Option V) : N.State χ v := by
  refine ⟨(N.fitchAssign χ v).val, fun hv => ?_⟩
  have leaf : (N.fitchPost χ v).1 = {χ ⟨v, hv⟩} := by rw [fitchPost, dite_eq_left hv]
  exact Finset.mem_singleton.mp (leaf.le (N.fitchAssign χ v).property)

/-- Algorithm 4's reported integer `UB`: add every post-order increment exactly once, then add
one for each second parent whose state belongs to the reticulation's set but differs from its
assigned state. The input network need not exclude sister reticulations.

Sources: Kannan and Wheeler (2012), Algorithms 3–4, including Algorithm 4, step 3. -/
noncomputable def fitchUB : ℕ :=
  (∑ v, (N.fitchPost χ v).2) + ∑ r : N.retic,
    if (N.fitchAssign χ (N.other r)).val ∈ (N.fitchPost χ (some r.val)).1 ∧
      (N.fitchAssign χ (N.other r)).val ≠ (N.fitchAssign χ (some r.val)).val then 1 else 0

private def miss (A : Finset S) (i : S) : ℕ := if i ∈ A then 0 else 1

private lemma post_count (v : Option V) (i : S) (hi : i ∈ (N.fitchPost χ v).1) :
    (N.fitchPost χ v).2 =
      (∑ w : {w // N.parent w = v}, miss (N.fitchPost χ (some w.val)).1 i) +
      ∑ r : {r : N.retic // N.other r = v}, miss (N.fitchPost χ (some r.val.val)).1 i := by
  classical
  conv_lhs => rw [fitchPost]
  rw [fitchPost] at hi
  split at hi
  · rename_i hl
    let : IsEmpty {w // N.parent w = v} := ⟨fun w => hl.1 w.val w.property⟩
    let : IsEmpty {r : N.retic // N.other r = v} := ⟨fun r => hl.2 r.val r.property⟩
    simp [hl]
  · rename_i hl
    rw [dite_eq_right hl]
    have he := increment_eq_missed hi
    simpa only [missedChildren, miss, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, Finset.sum_eq_multiset_sum] using he

private lemma post_total :
    (∑ v, (N.fitchPost χ v).2) =
      (∑ w, miss (N.fitchPost χ (some w)).1 (N.fitchAssign χ (N.parent w)).val) +
      ∑ r : N.retic, miss (N.fitchPost χ (some r.val)).1 (N.fitchAssign χ (N.other r)).val := by
  rw [← Fintype.sum_fiberwise N.parent (fun w =>
    miss (N.fitchPost χ (some w)).1 (N.fitchAssign χ (N.parent w)).val),
    ← Fintype.sum_fiberwise N.other (fun r =>
    miss (N.fitchPost χ (some r.val)).1 (N.fitchAssign χ (N.other r)).val),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [N.post_count χ v _ (N.fitchAssign χ v).property]
  congr 1 <;> apply Finset.sum_congr rfl <;> rintro ⟨w, hw⟩ _ <;> subst v <;> rfl

private lemma inherit_state (w : V)
    (h : (N.fitchAssign χ (N.parent w)).val ∈ (N.fitchPost χ (some w)).1) :
    (N.fitchAssign χ (some w)).val = (N.fitchAssign χ (N.parent w)).val := by
  conv_lhs => rw [fitchAssign]
  simp [h]

/-- For a finite nonempty alphabet and a character on the original leaves, the unit-cost
hardwired score of the extension returned by Algorithm 4 equals its reported natural number
`UB`. In particular `UB` bounds the optimum from above. This uses all incoming edges, not a
displayed tree, and assumes nothing about sister reticulations.

Sources: Kannan and Wheeler (2012), Algorithms 3–4, including the score correction. -/
theorem fitch_cost_eq_UB :
    let c := fun i j : S => ((if i = j then 0 else 1 : ℕ) : ℝ)
    N.hardwiredCost χ c (N.fitchExtension χ) = (N.fitchUB χ : ℝ) ∧
      N.hardwiredScore χ c ≤ (N.fitchUB χ : ℝ) := by
  intro c
  let x (v : Option V) := (N.fitchAssign χ v).val
  let A (v : Option V) := (N.fitchPost χ v).1
  let delta (i j : S) : ℕ := if i = j then 0 else 1
  have primary (w : V) : delta (x (N.parent w)) (x (some w)) =
      miss (A (some w)) (x (N.parent w)) := by
    by_cases h : x (N.parent w) ∈ A (some w)
    · have he : x (some w) = x (N.parent w) := N.inherit_state χ w h
      simp [delta, miss, h, he]
    · have ne : x (N.parent w) ≠ x (some w) := fun he =>
        h (he ▸ (N.fitchAssign χ (some w)).property)
      simp [delta, miss, h, ne]
  have other (r : N.retic) : delta (x (N.other r)) (x (some r.val)) =
      miss (A (some r.val)) (x (N.other r)) +
      (if x (N.other r) ∈ A (some r.val) ∧ x (N.other r) ≠ x (some r.val) then 1 else 0) := by
    by_cases h : x (N.other r) ∈ A (some r.val)
    · by_cases he : x (N.other r) = x (some r.val)
      · have hc : x (some r.val) ∈ A (some r.val) := (N.fitchAssign χ _).property
        simp [delta, miss, he, hc]
      · simp [delta, miss, h, he]
    · have ne : x (N.other r) ≠ x (some r.val) := fun he => h (he ▸ (N.fitchAssign χ _).property)
      simp [delta, miss, h, ne]
  have total : (∑ w, delta (x (N.parent w)) (x (some w))) +
      (∑ r : N.retic, delta (x (N.other r)) (x (some r.val))) = N.fitchUB χ := by
    simp_rw [primary, other]
    rw [Finset.sum_add_distrib, fitchUB, N.post_total]
    exact (Nat.add_assoc ..).symm
  have cost : N.hardwiredCost χ c (N.fitchExtension χ) = (N.fitchUB χ : ℝ) := by
    simpa only [hardwiredCost, splitCost, fitchExtension, c, delta, x, Nat.cast_add, Nat.cast_sum]
      using congrArg (Nat.cast : ℕ → ℝ) total
  exact ⟨cost, (N.sankoff_bounds χ c (N.fitchExtension χ)).2.trans cost.le⟩

end Network
end Phylogenetics.EdgeSumParsimony
