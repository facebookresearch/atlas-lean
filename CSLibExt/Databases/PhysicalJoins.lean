/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebra

/-!
# Physical join operators

The join algorithms that query engines execute, proved to compute the natural join (`join`):
**nested-loop join** (`nestedLoopJoin`), **block nested-loop join** (`blockNestedLoopJoin`),
**merge join** (`mergeJoin`) over inputs sorted by a join key, **sort-merge join**
(`sortMergeJoin`), and **hash join** (`hashJoin`). Each operator takes lists of tuples, which
may contain duplicates; except for `mergeJoin`, whose inputs are sorted by the join key, the
inputs may come in any order (`blockNestedLoopJoin` takes lists of blocks), and its
correctness theorem says the set of output tuples is the natural join of the sets of input
tuples. This file covers set semantics only, and output order is not specified; the output
multiplicities (bag semantics) are in `CSLibExt.Databases.PhysicalJoinMultiplicities`.

`Tuple.restrict_inter_eq_of_compatible` says compatible tuples over schemas `S` and `S'` agree
on `S ∩ S'`; it justifies using the restriction to the common attributes as the join key in
`sortMergeJoin_toFinset_of_isOver` and `hashJoin_toFinset_of_isOver`.

## References

* A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition,
  McGraw-Hill, 2019, Chapter 15 (Query Processing): nested-loop join, block nested-loop join,
  merge join and hash join. The Lean definitions and proofs here are original.
-/

@[expose] public section

namespace Cslib.Databases

open Tuple

/-! ### Nested-loop and block nested-loop join -/

/-- **Nested-loop join.** For lists `r` and `s` of tuples, the outer loop runs over `r` and the
inner loop over `s`; each compatible pair `(t, u)` contributes the merge `merge t u`. Input
lists may contain duplicates and come in any order. Deciding compatibility needs
`[Fintype A]` and `[DecidableEq D]`. -/
def nestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D] (r s : List (Tuple A D)) :
    List (Tuple A D) :=
  r.flatMap fun t => (s.filter fun u => decide (Compatible t u)).map fun u => merge t u

/-- Membership in the nested-loop join: a tuple is in the output iff it is the merge of a
compatible pair of a tuple of `r` and a tuple of `s`. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem mem_nestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D] {r s : List (Tuple A D)}
    {x : Tuple A D} :
    x ∈ nestedLoopJoin r s ↔ ∃ t ∈ r, ∃ u ∈ s, Compatible t u ∧ merge t u = x := by
  simp [nestedLoopJoin, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc]

/-- **Nested-loop join refines the natural join (set semantics).** For all lists `r` and `s`
of tuples, the set of output tuples of `nestedLoopJoin r s` is the natural join of the sets of
input tuples. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem nestedLoopJoin_toFinset {A D : Type*} [Fintype A] [DecidableEq D]
    (r s : List (Tuple A D)) :
    (nestedLoopJoin r s).toFinset = join r.toFinset s.toFinset := by
  ext x
  simp [List.mem_toFinset, mem_nestedLoopJoin, mem_join]

/-- **Block nested-loop join.** The outer input is given as a list `rs` of blocks and the inner
input as a list `ss` of blocks (for example, the pages of each relation). For each outer block
the inner input is scanned once, block by block, and each pair of blocks is joined by nested
loops. Needs `[Fintype A]` and `[DecidableEq D]`. -/
def blockNestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D]
    (rs ss : List (List (Tuple A D))) : List (Tuple A D) :=
  rs.flatMap fun rb => ss.flatMap fun sb => nestedLoopJoin rb sb

/-- **Block nested-loop join refines the natural join (set semantics), for every partition of
the inputs into blocks.** For all lists of blocks `rs` and `ss`, the set of output tuples is the
natural join of the sets of tuples of the concatenated inputs `rs.flatten` and `ss.flatten`.
No hypothesis on block sizes is needed. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem blockNestedLoopJoin_toFinset {A D : Type*} [Fintype A] [DecidableEq D]
    (rs ss : List (List (Tuple A D))) :
    (blockNestedLoopJoin rs ss).toFinset = join rs.flatten.toFinset ss.flatten.toFinset := by
  ext x
  simp only [List.mem_toFinset, blockNestedLoopJoin, List.mem_flatMap, mem_nestedLoopJoin,
    mem_join, List.mem_flatten]
  constructor
  · rintro ⟨rb, hrb, sb, hsb, t, htrb, u, husb, hcomp, rfl⟩
    exact ⟨t, ⟨rb, hrb, htrb⟩, u, ⟨sb, hsb, husb⟩, hcomp, rfl⟩
  · rintro ⟨t, ⟨rb, hrb, htrb⟩, u, ⟨sb, hsb, husb⟩, hcomp, rfl⟩
    exact ⟨rb, hrb, sb, hsb, t, htrb, u, husb, hcomp, rfl⟩

/-! ### Join keys -/

/-- **Compatible tuples agree on the common attributes.** If `t` is a tuple over the schema
`S`, `u` is a tuple over the schema `S'`, and `t` and `u` are compatible, then their
restrictions to the common attributes `S ∩ S'` are equal. Needs `[DecidableEq A]`. -/
theorem Tuple.restrict_inter_eq_of_compatible {A D : Type*} [DecidableEq A] {S S' : Finset A}
    {t u : Tuple A D} (ht : t.IsOver S) (hu : u.IsOver S') (h : Compatible t u) :
    t.restrict (S ∩ S') = u.restrict (S ∩ S') := by
  funext a
  by_cases ha : a ∈ S ∩ S'
  · obtain ⟨haS, haS'⟩ := Finset.mem_inter.mp ha
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((ht a).2 haS)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hu a).2 haS')
    rcases h a with h' | h' | h'
    · rw [hx] at h'
      simp at h'
    · rw [hy] at h'
      simp at h'
    · simp only [restrict_apply, ite_eq_left ha]
      exact h'
  · simp only [restrict_apply, ite_eq_right ha]

/-! ### Merge join and sort-merge join -/

/-- The head of a list sorted by `key` has the least key. Needs a linear order on `κ`. -/
private theorem pairwise_head_le {A D κ : Type*} [LinearOrder κ] {key : Tuple A D → κ}
    {a x : Tuple A D} {l : List (Tuple A D)}
    (h : (a :: l).Pairwise fun t t' => key t ≤ key t') (hx : x ∈ a :: l) :
    key a ≤ key x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact le_rfl
  · exact (List.pairwise_cons.mp h).1 x hx

/-- Every element of the `takeWhile (key · = k)` prefix has key `k`. Needs a linear order on
the key type `κ`. -/
private theorem key_eq_of_mem_takeWhile {A D κ : Type*} [LinearOrder κ]
    {key : Tuple A D → κ} {k : κ} {l : List (Tuple A D)} {x : Tuple A D}
    (hx : x ∈ l.takeWhile fun y => decide (key y = k)) : key x = k := by
  induction l with
  | nil => simp at hx
  | cons a l' ih =>
    by_cases hpa : key a = k
    · have htw : (a :: l').takeWhile (fun y => decide (key y = k)) =
          a :: l'.takeWhile (fun y => decide (key y = k)) := by simp [hpa]
      rw [htw] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpa
      · exact ih hx
    · have htw : (a :: l').takeWhile (fun y => decide (key y = k)) = [] := by simp [hpa]
      rw [htw] at hx
      simp at hx

/-- In a list sorted by `key` where every key is at least `k`, every element past the
`takeWhile (key · = k)` prefix has key different from `k`. Needs a linear order on `κ`. -/
private theorem key_ne_of_mem_dropWhile {A D κ : Type*} [LinearOrder κ]
    {key : Tuple A D → κ} {k : κ} {l : List (Tuple A D)} {x : Tuple A D}
    (hord : l.Pairwise fun t t' => key t ≤ key t') (hge : ∀ y ∈ l, k ≤ key y)
    (hx : x ∈ l.dropWhile fun y => decide (key y = k)) : key x ≠ k := by
  induction l with
  | nil => simp at hx
  | cons a l' ih =>
    by_cases hpa : key a = k
    · have htw : (a :: l').dropWhile (fun y => decide (key y = k)) =
          l'.dropWhile (fun y => decide (key y = k)) := by simp [hpa]
      rw [htw] at hx
      exact ih (List.pairwise_cons.mp hord).2
        (fun y hy => hge y (List.mem_cons_of_mem a hy)) hx
    · have htw : (a :: l').dropWhile (fun y => decide (key y = k)) = a :: l' := by
        simp [hpa]
      rw [htw] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpa
      · have hkle : k ≤ key a := hge a (List.mem_cons.mpr (Or.inl rfl))
        have hklt : k < key a := lt_of_le_of_ne hkle (Ne.symm hpa)
        have hle : key a ≤ key x := (List.pairwise_cons.mp hord).1 x hx
        have hlt : k < key x := lt_of_lt_of_le hklt hle
        exact ne_of_gt hlt

/-- The merge phase of merge join, with `fuel` bounding the number of steps. On inputs sorted
by `key`, it advances the side whose head has the smaller key; when the head keys are equal
it takes the maximal prefix of each side with that key (the groups of equal join values,
duplicates included), joins the two groups by nested loops, which also checks compatibility,
and continues after both groups. Needs `[Fintype A]`, `[DecidableEq D]` and a linear order
on the key type `κ`. -/
def mergeJoinAux {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    (key : Tuple A D → κ) : ℕ → List (Tuple A D) → List (Tuple A D) → List (Tuple A D)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | n + 1, t :: r, u :: s =>
    if key t < key u then mergeJoinAux key n r (u :: s)
    else if key u < key t then mergeJoinAux key n (t :: r) s
    else
      nestedLoopJoin ((t :: r).takeWhile fun x => decide (key x = key t))
          ((u :: s).takeWhile fun y => decide (key y = key t)) ++
        mergeJoinAux key n ((t :: r).dropWhile fun x => decide (key x = key t))
          ((u :: s).dropWhile fun y => decide (key y = key t))

/-- **Merge join** of two inputs sorted by the join key `key`, with enough fuel for every
step (each step consumes at least one tuple). Needs `[Fintype A]`, `[DecidableEq D]` and a
linear order on the key type `κ`. -/
def mergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    (key : Tuple A D → κ) (r s : List (Tuple A D)) : List (Tuple A D) :=
  mergeJoinAux key (r.length + s.length) r s

/-- The merge-join auxiliary function refines the natural join when the fuel covers both
inputs, both inputs are sorted by `key`, and `key` is a join key for them. Needs
`[Fintype A]`, `[DecidableEq D]` and a linear order on the key type `κ`. -/
private theorem mergeJoinAux_toFinset {A D κ : Type*} [Fintype A] [DecidableEq D]
    [LinearOrder κ] {key : Tuple A D → κ} (n : ℕ) : ∀ {r s : List (Tuple A D)},
    r.length + s.length ≤ n →
    r.Pairwise (fun t t' => key t ≤ key t') →
    s.Pairwise (fun u u' => key u ≤ key u') →
    (∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) →
    (mergeJoinAux key n r s).toFinset = join r.toFinset s.toFinset := by
  induction n with
  | zero =>
    intro r s hn _ _ _
    have hr0 : r = [] := List.length_eq_zero_iff.mp (by omega)
    have hs0 : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst hr0
    subst hs0
    simp only [mergeJoinAux, List.toFinset_nil]
    ext x
    simp [mem_join]
  | succ n ih =>
    intro r s hn hr hs hkey
    cases r with
    | nil =>
      simp only [mergeJoinAux, List.toFinset_nil]
      ext x
      simp [mem_join]
    | cons t r =>
      cases s with
      | nil =>
        simp only [mergeJoinAux, List.toFinset_nil]
        ext x
        simp [mem_join]
      | cons u s =>
        simp only [mergeJoinAux]
        by_cases hlt : key t < key u
        · simp only [ite_eq_left hlt]
          have hr' : r.Pairwise fun t t' => key t ≤ key t' := (List.pairwise_cons.mp hr).2
          have hn' : r.length + (u :: s).length ≤ n := by
            simp only [List.length_cons] at hn ⊢
            omega
          have hkey' : ∀ t' ∈ r, ∀ u' ∈ u :: s, Compatible t' u' → key t' = key u' :=
            fun t' ht' u' hu' h => hkey t' (List.mem_cons_of_mem t ht') u' hu' h
          rw [ih hn' hr' hs hkey']
          ext x
          simp only [mem_join, List.mem_toFinset]
          constructor
          · rintro ⟨t', ht', u', hu', hcomp, rfl⟩
            exact ⟨t', List.mem_cons_of_mem t ht', u', hu', hcomp, rfl⟩
          · rintro ⟨t', ht', u', hu', hcomp, rfl⟩
            rw [List.mem_cons] at ht'
            rcases ht' with ht' | ht'
            · exfalso
              rw [ht'] at hcomp
              have hkeq := hkey t (List.mem_cons.mpr (Or.inl rfl)) u' hu' hcomp
              have hle : key u ≤ key u' := pairwise_head_le hs hu'
              have hlt' : key t < key u' := lt_of_lt_of_le hlt hle
              rw [hkeq] at hlt'
              exact lt_irrefl _ hlt'
            · exact ⟨t', ht', u', hu', hcomp, rfl⟩
        · by_cases hgt : key u < key t
          · simp only [ite_eq_right hlt, ite_eq_left hgt]
            have hs' : s.Pairwise fun u u' => key u ≤ key u' := (List.pairwise_cons.mp hs).2
            have hn' : (t :: r).length + s.length ≤ n := by
              simp only [List.length_cons] at hn ⊢
              omega
            have hkey' : ∀ t' ∈ t :: r, ∀ u' ∈ s, Compatible t' u' → key t' = key u' :=
              fun t' ht' u' hu' h => hkey t' ht' u' (List.mem_cons_of_mem u hu') h
            rw [ih hn' hr hs' hkey']
            ext x
            simp only [mem_join, List.mem_toFinset]
            constructor
            · rintro ⟨t', ht', u', hu', hcomp, rfl⟩
              exact ⟨t', ht', u', List.mem_cons_of_mem u hu', hcomp, rfl⟩
            · rintro ⟨t', ht', u', hu', hcomp, rfl⟩
              rw [List.mem_cons] at hu'
              rcases hu' with hu' | hu'
              · exfalso
                rw [hu'] at hcomp
                have hkeq := hkey t' ht' u (List.mem_cons.mpr (Or.inl rfl)) hcomp
                have hle : key t ≤ key t' := pairwise_head_le hr ht'
                have hlt' : key u < key t' := lt_of_lt_of_le hgt hle
                rw [← hkeq] at hlt'
                exact lt_irrefl _ hlt'
              · exact ⟨t', ht', u', hu', hcomp, rfl⟩
          · simp only [ite_eq_right hlt, ite_eq_right hgt]
            have hke : key t = key u := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
            have hg1eq : (t :: r).takeWhile (fun x => decide (key x = key t)) =
                t :: r.takeWhile (fun x => decide (key x = key t)) := by simp
            have hg2eq : (u :: s).takeWhile (fun y => decide (key y = key t)) =
                u :: s.takeWhile (fun y => decide (key y = key t)) := by simp [hke.symm]
            have happ1 : ((t :: r).takeWhile fun x => decide (key x = key t)) ++
                ((t :: r).dropWhile fun x => decide (key x = key t)) = t :: r :=
              List.takeWhile_append_dropWhile
            have happ2 : ((u :: s).takeWhile fun y => decide (key y = key t)) ++
                ((u :: s).dropWhile fun y => decide (key y = key t)) = u :: s :=
              List.takeWhile_append_dropWhile
            have hlen1 : (((t :: r).dropWhile fun x => decide (key x = key t))).length <
                (t :: r).length := by
              have h := congrArg List.length happ1
              rw [hg1eq] at h
              simp only [List.length_append, List.length_cons] at h ⊢
              omega
            have hlen2 : (((u :: s).dropWhile fun y => decide (key y = key t))).length <
                (u :: s).length := by
              have h := congrArg List.length happ2
              rw [hg2eq] at h
              simp only [List.length_append, List.length_cons] at h ⊢
              omega
            have hn' : (((t :: r).dropWhile fun x => decide (key x = key t))).length +
                (((u :: s).dropWhile fun y => decide (key y = key t))).length ≤ n := by
              simp only [List.length_cons] at hlen1 hlen2 hn ⊢
              omega
            have hd1ord : (((t :: r).dropWhile fun x => decide (key x = key t))).Pairwise
                fun t t' => key t ≤ key t' :=
              List.Pairwise.sublist (List.dropWhile_sublist _) hr
            have hd2ord : (((u :: s).dropWhile fun y => decide (key y = key t))).Pairwise
                fun u u' => key u ≤ key u' :=
              List.Pairwise.sublist (List.dropWhile_sublist _) hs
            have hsubd1 : ((t :: r).dropWhile fun x => decide (key x = key t)) ⊆ (t :: r) :=
              List.dropWhile_subset _
            have hsubd2 : ((u :: s).dropWhile fun y => decide (key y = key t)) ⊆ (u :: s) :=
              List.dropWhile_subset _
            have hsubg1 : ((t :: r).takeWhile fun x => decide (key x = key t)) ⊆ (t :: r) :=
              List.takeWhile_subset _
            have hsubg2 : ((u :: s).takeWhile fun y => decide (key y = key t)) ⊆ (u :: s) :=
              List.takeWhile_subset _
            have hkey' : ∀ t' ∈ ((t :: r).dropWhile fun x => decide (key x = key t)),
                ∀ u' ∈ ((u :: s).dropWhile fun y => decide (key y = key t)),
                Compatible t' u' → key t' = key u' :=
              fun t' ht' u' hu' h => hkey t' (hsubd1 ht') u' (hsubd2 hu') h
            have hIH := ih hn' hd1ord hd2ord hkey'
            rw [List.toFinset_append, nestedLoopJoin_toFinset, hIH]
            have hsplit1 : (t :: r).toFinset =
                ((t :: r).takeWhile fun x => decide (key x = key t)).toFinset ∪
                  ((t :: r).dropWhile fun x => decide (key x = key t)).toFinset := by
              have h := congrArg List.toFinset happ1
              rw [List.toFinset_append] at h
              exact h.symm
            have hsplit2 : (u :: s).toFinset =
                ((u :: s).takeWhile fun y => decide (key y = key t)).toFinset ∪
                  ((u :: s).dropWhile fun y => decide (key y = key t)).toFinset := by
              have h := congrArg List.toFinset happ2
              rw [List.toFinset_append] at h
              exact h.symm
            have hge1 : ∀ y ∈ t :: r, key t ≤ key y := fun y hy => pairwise_head_le hr hy
            have hge2 : ∀ y ∈ u :: s, key t ≤ key y := by
              intro y hy
              rw [hke]
              exact pairwise_head_le hs hy
            have hk1 : ∀ x ∈ ((t :: r).takeWhile fun x => decide (key x = key t)),
                key x = key t :=
              fun x hx => key_eq_of_mem_takeWhile hx
            have hk2 : ∀ y ∈ ((u :: s).takeWhile fun y => decide (key y = key t)),
                key y = key t :=
              fun y hy => key_eq_of_mem_takeWhile hy
            have hd1 : ∀ x ∈ ((t :: r).dropWhile fun x => decide (key x = key t)),
                key x ≠ key t :=
              fun x hx => key_ne_of_mem_dropWhile hr hge1 hx
            have hd2 : ∀ y ∈ ((u :: s).dropWhile fun y => decide (key y = key t)),
                key y ≠ key t :=
              fun y hy => key_ne_of_mem_dropWhile hs hge2 hy
            ext x
            simp only [Finset.mem_union, mem_join]
            rw [hsplit1, hsplit2]
            simp only [Finset.mem_union]
            constructor
            · rintro (⟨t', ht', u', hu', hcomp, rfl⟩ | ⟨t', ht', u', hu', hcomp, rfl⟩)
              · exact ⟨t', Or.inl ht', u', Or.inl hu', hcomp, rfl⟩
              · exact ⟨t', Or.inr ht', u', Or.inr hu', hcomp, rfl⟩
            · rintro ⟨t', ht', u', hu', hcomp, rfl⟩
              rcases ht' with ht' | ht' <;> rcases hu' with hu' | hu'
              · exact Or.inl ⟨t', ht', u', hu', hcomp, rfl⟩
              · exfalso
                have ht'l := List.mem_toFinset.mp ht'
                have hu'l := List.mem_toFinset.mp hu'
                have e1 : key t' = key t := hk1 t' ht'l
                have e2 : key u' ≠ key t := hd2 u' hu'l
                have e3 : key t' = key u' := hkey t' (hsubg1 ht'l) u' (hsubd2 hu'l) hcomp
                rw [e3] at e1
                exact e2 e1
              · exfalso
                have ht'l := List.mem_toFinset.mp ht'
                have hu'l := List.mem_toFinset.mp hu'
                have e1 : key t' ≠ key t := hd1 t' ht'l
                have e2 : key u' = key t := hk2 u' hu'l
                have e3 : key t' = key u' := hkey t' (hsubd1 ht'l) u' (hsubg2 hu'l) hcomp
                rw [← e3] at e2
                exact e1 e2
              · exact Or.inr ⟨t', ht', u', hu', hcomp, rfl⟩

/-- **Merge join refines the natural join (set semantics).** Hypotheses: a linear order on
the key type `κ`; both inputs sorted by `key` (`hr`, `hs`, as `List.Pairwise` of `≤` on keys,
so equal keys may repeat); and `key` is a join key for these inputs (`hkey`): compatible
tuples of `r` and `s` have equal keys. Groups of equal keys of any size are handled. Needs
`[Fintype A]` and `[DecidableEq D]`. -/
theorem mergeJoin_toFinset {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hr : r.Pairwise fun t t' => key t ≤ key t') (hs : s.Pairwise fun u u' => key u ≤ key u')
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (mergeJoin key r s).toFinset = join r.toFinset s.toFinset := by
  unfold mergeJoin
  exact mergeJoinAux_toFinset _ le_rfl hr hs hkey

/-- **Sort-merge join:** sort both inputs by `key` with `List.mergeSort`, then merge join.
Needs `[Fintype A]`, `[DecidableEq D]` and a linear order on the key type `κ`. -/
def sortMergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    (key : Tuple A D → κ) (r s : List (Tuple A D)) : List (Tuple A D) :=
  mergeJoin key (r.mergeSort fun t t' => decide (key t ≤ key t'))
    (s.mergeSort fun u u' => decide (key u ≤ key u'))

/-- Sorting by `key` with `List.mergeSort` produces a list sorted by `key`. Needs a linear
order on the key type `κ`. -/
private theorem pairwise_mergeSort_key {A D κ : Type*} [LinearOrder κ]
    {key : Tuple A D → κ} (r : List (Tuple A D)) :
    (r.mergeSort fun t t' => decide (key t ≤ key t')).Pairwise fun t t' => key t ≤ key t' := by
  have htrans : ∀ a b c : Tuple A D, key a ≤ key b → key b ≤ key c → key a ≤ key c :=
    fun _ _ _ hab hbc => le_trans hab hbc
  have h := List.pairwise_mergeSort (le := fun t t' => decide (key t ≤ key t'))
    (fun a b c hab hbc => by
      have hab' : key a ≤ key b := by simpa using hab
      have hbc' : key b ≤ key c := by simpa using hbc
      simpa using htrans a b c hab' hbc')
    (fun a b => by simpa using le_total (key a) (key b))
    r
  exact h.imp fun hab => by simpa using hab

/-- **Sort-merge join refines the natural join (set semantics).** Hypotheses: a linear order
on the key type `κ`, and `key` is a join key for the inputs (`hkey`): compatible tuples of `r`
and `s` have equal keys. The inputs need not be sorted. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem sortMergeJoin_toFinset {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (sortMergeJoin key r s).toFinset = join r.toFinset s.toFinset := by
  unfold sortMergeJoin
  have hperm1 : List.Perm (r.mergeSort fun t t' => decide (key t ≤ key t')) r :=
    List.mergeSort_perm _ _
  have hperm2 : List.Perm (s.mergeSort fun u u' => decide (key u ≤ key u')) s :=
    List.mergeSort_perm _ _
  have hkey' : ∀ t ∈ (r.mergeSort fun t t' => decide (key t ≤ key t')),
      ∀ u ∈ (s.mergeSort fun u u' => decide (key u ≤ key u')),
      Compatible t u → key t = key u :=
    fun t ht u hu h => hkey t (hperm1.mem_iff.mp ht) u (hperm2.mem_iff.mp hu) h
  rw [mergeJoin_toFinset (pairwise_mergeSort_key r) (pairwise_mergeSort_key s) hkey']
  congr 1
  · ext x
    simp only [List.mem_toFinset]
    exact hperm1.mem_iff
  · ext x
    simp only [List.mem_toFinset]
    exact hperm2.mem_iff

/-- **Sort-merge join of relations on their common attributes.** If `r` lists a relation over
the schema `S` and `s` a relation over the schema `S'`, then sort-merge join with the key
`enc (t.restrict (S ∩ S'))`, for any map `enc` into a linear order `κ`, computes the natural
join (set semantics: the output as a `Finset`, via `toFinset`). Needs `[Fintype A]`,
`[DecidableEq A]` and `[DecidableEq D]`. -/
theorem sortMergeJoin_toFinset_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] [LinearOrder κ] {S S' : Finset A} (enc : Tuple A D → κ)
    {r s : List (Tuple A D)} (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (sortMergeJoin (fun t => enc (t.restrict (S ∩ S'))) r s).toFinset =
      join r.toFinset s.toFinset := by
  apply sortMergeJoin_toFinset
  intro t ht u hu hcomp
  have h := Tuple.restrict_inter_eq_of_compatible (hr t (List.mem_toFinset.mpr ht))
    (hs u (List.mem_toFinset.mpr hu)) hcomp
  simp only [h]

/-! ### Hash join -/

/-- **Hash join** with `m` partitions: the partitioning function `h` maps the join key
`key t` of each tuple to a partition index; partition `i` of `r` and partition `i` of `s` are
joined by nested loops, and the results are concatenated over `i`. Within each partition, the
operator emits the merge of every compatible pair. If compatible input tuples have equal keys,
pairs with different keys are rejected even when their hashes coincide. Needs
`[Fintype A]` and `[DecidableEq D]`. -/
def hashJoin {A D κ : Type*} [Fintype A] [DecidableEq D] {m : ℕ} (key : Tuple A D → κ)
    (h : κ → Fin m) (r s : List (Tuple A D)) : List (Tuple A D) :=
  (List.finRange m).flatMap fun i =>
    nestedLoopJoin (r.filter fun t => decide (h (key t) = i))
      (s.filter fun u => decide (h (key u) = i))

/-- **Hash join refines the natural join (set semantics), for every partitioning function.**
Hypothesis: `key` is a join key for the inputs (`hkey`): compatible tuples of `r` and `s` have
equal keys. The number of partitions `m` and the function `h` are arbitrary (collisions
allowed). Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem hashJoin_toFinset {A D κ : Type*} [Fintype A] [DecidableEq D] {m : ℕ}
    {key : Tuple A D → κ} (h : κ → Fin m) {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (hashJoin key h r s).toFinset = join r.toFinset s.toFinset := by
  ext x
  simp only [List.mem_toFinset, hashJoin, List.mem_flatMap, List.mem_finRange,
    mem_nestedLoopJoin, mem_join, true_and]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨i, t, htrt, u, husu, hcomp, rfl⟩
    exact ⟨t, htrt.1, u, husu.1, hcomp, rfl⟩
  · rintro ⟨t, htr, u, hus, hcomp, rfl⟩
    have hkk : key t = key u := hkey t htr u hus hcomp
    refine ⟨h (key t), t, ⟨htr, ?_⟩, u, ⟨hus, ?_⟩, hcomp, rfl⟩
    · simp
    · simp [hkk]

/-- **Hash join of relations on their common attributes.** If `r` lists a relation over the
schema `S` and `s` a relation over the schema `S'`, then hash join with the key
`enc (t.restrict (S ∩ S'))`, for any map `enc` and any partitioning function `h`, computes the
natural join (set semantics: the output as a `Finset`, via `toFinset`). Needs `[Fintype A]`,
`[DecidableEq A]` and `[DecidableEq D]`. -/
theorem hashJoin_toFinset_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {m : ℕ} {S S' : Finset A} (enc : Tuple A D → κ) (h : κ → Fin m) {r s : List (Tuple A D)}
    (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (hashJoin (fun t => enc (t.restrict (S ∩ S'))) h r s).toFinset =
      join r.toFinset s.toFinset := by
  apply hashJoin_toFinset
  intro t ht u hu hcomp
  have hrr := Tuple.restrict_inter_eq_of_compatible (hr t (List.mem_toFinset.mpr ht))
    (hs u (List.mem_toFinset.mpr hu)) hcomp
  simp only [hrr]

end Cslib.Databases
