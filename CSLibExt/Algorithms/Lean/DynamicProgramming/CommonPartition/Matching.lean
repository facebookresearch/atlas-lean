/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Table

/-!
# Matching a fixed cut of the target string

Read source blocks as a permutation of the original target block indices. Mapping a
permutation forward preserves its block multiset. Conversely, lifting a permutation of
block *values* to indices consumes a distinct occurrence on each match; this direction
must not assume the block-value lookup is injective.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPartition
open Finset List.WordTiling

private theorem read_range (Q : List (List ℕ)) : pieces Q (List.range Q.length) = Q := by
  apply List.ext_getElem
  · simp [pieces]
  · intro i _ h; simp [pieces,List.getElem?_eq_getElem h]

/-- **Any permutation of all target occurrences yields exactly the same block multiset.** If `l` is
a permutation of `0, …, Q.length - 1`, then `pieces Q l` is a permutation of `Q`.

Source: derived here (mapping labeled permutations through block lookup). -/
theorem pieces_perm {Q : List (List ℕ)} {l} (h : l.Perm (List.range Q.length)) :
    (pieces Q l).Perm Q := (h.map (fun i => Q.getD i [])).trans (List.Perm.of_eq (read_range Q))

private theorem decorate {α β : Type*} (f : α → β) (P : List β) (ids : List α)
    (perm : P.Perm (ids.map f)) : ∃ l : List α, l.Perm ids ∧ l.map f = P := by
  induction P generalizing ids with
  | nil =>
    have eq := perm.length_eq; simp only [List.length_nil,List.length_map] at eq
    obtain rfl := List.length_eq_zero_iff.mp eq.symm; exact ⟨[],.nil,rfl⟩
  | cons v P ih =>
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_cons_self ..))
    obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    have slide : (a++x::b).Perm (x::(a++b)) := List.perm_middle
    obtain ⟨q,p,eq⟩ := ih (a++b) ((perm.trans (slide.map f)).cons_inv)
    exact ⟨x::q,(p.cons x).trans slide.symm,by simp [eq]⟩

-- Two copies of an equal word cannot be matched to the same target occurrence.
/-- **Lift a permutation of possibly repeated equal block words to occurrence IDs.** If `P` is a
permutation of `Q`, there are indices `ids`, a permutation of `0, …, Q.length - 1`, with
`pieces Q ids = P`.

Source: consume-and-relabel argument for the repository's block permutation relation. -/
theorem occurrence_lift {P Q : List (List ℕ)} (h : P.Perm Q) :
    ∃ ids, ids.Perm (List.range Q.length) ∧ pieces Q ids = P := by
  apply decorate (fun i => Q.getD i []) P (List.range Q.length)
  exact h.trans (List.Perm.of_eq (read_range Q).symm)

private theorem labels_iff {l : List ℕ} {n} : l.Perm (List.range n) ↔
    l.Nodup ∧ l.toFinset = range n := by
  constructor
  · intro h; refine ⟨h.nodup_iff.mpr List.nodup_range,?_⟩; ext i
    simpa only [List.mem_toFinset,mem_range,List.mem_range] using (h.mem_iff (a := i))
  · rintro ⟨nd,eq⟩; apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr; intro i
    simpa only [List.mem_toFinset,mem_range,List.mem_range] using
      (show i ∈ l.toFinset ↔ i ∈ range n by rw [eq])

/-- **Can this destination tiling spell the entire source with each block used exactly once?**
`matchOne A Q` is the entry for `range Q.length` in `layer A Q (range Q.length) Q.length` (or
`none`), kept only if its blocks concatenate to exactly `A`.

Source: full-subset lookup and final whole-word check, developed here. -/
def matchOne (A : List ℕ) (Q : List (List ℕ)) :=
  let U := range Q.length
  (((layer A Q U Q.length).lookup U).getD none).filter (fun ids => (pieces Q ids).flatten == A)

/-- **Presence and content of a fixed-tiling match.** `matchOne A Q` returns a value exactly when
some permutation `P` of `Q` has `P.flatten = A`, and every returned `ids` is a permutation of
`0, …, Q.length - 1` with `(pieces Q ids).flatten = A`.

Source: derived here (occurrence lifting, same-prefix dominance and the table invariant). -/
theorem matchOne_spec (A : List ℕ) (Q : List (List ℕ)) :
    ((matchOne A Q).isSome ↔ ∃ P : List (List ℕ), P.Perm Q ∧ P.flatten = A) ∧
    ∀ ids, matchOne A Q = some ids →
      ids.Perm (List.range Q.length) ∧ (pieces Q ids).flatten = A := by
  let U := range Q.length; let ans := ((layer A Q U Q.length).lookup U).getD none
  have spec : Exact A Q U ans := layer_exact _ _ _ _ _ Subset.rfl (by simp [U])
  have sound {ids} (ret : matchOne A Q = some ids) :
      ids.Perm (List.range Q.length) ∧ (pieces Q ids).flatten = A := by
    obtain ⟨h,eq⟩ := Option.filter_eq_some_iff.mp ret; have ok := spec.2 _ h
    exact ⟨labels_iff.mpr ⟨ok.1,ok.2.1⟩,beq_iff_eq.mp eq⟩
  refine ⟨⟨?_,?_⟩,fun _ => sound⟩
  · intro yes; obtain ⟨ids,ret⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨pm,eq⟩ := sound ret; exact ⟨_,pieces_perm pm,eq⟩
  · rintro ⟨P,p,flat⟩; obtain ⟨ids,pm,spells⟩ := occurrence_lift p
    have q := labels_iff.mp pm
    have fits : Fits A Q U ids := ⟨q.1,q.2,by rw [spells,flat]⟩
    obtain ⟨win,found⟩ := Option.isSome_iff_exists.mp (spec.1.mpr ⟨_,fits⟩)
    have eq := (prefix_agree (spec.2 _ found) fits).trans
      ((congrArg List.flatten spells).trans flat)
    exact Option.isSome_iff_exists.mpr ⟨win,Option.filter_eq_some_iff.mpr ⟨found,beq_iff_eq.mpr eq⟩⟩

end Cslib.Algorithms.Lean.CommonPartition
