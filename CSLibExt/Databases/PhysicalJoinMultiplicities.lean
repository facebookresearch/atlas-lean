/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.PhysicalJoins

/-!
# Physical join operators: output multiplicities

The physical join operators of `CSLibExt.Databases.PhysicalJoins` (nested-loop, block
nested-loop, merge, sort-merge and hash join) keep every input occurrence. This file proves that
they compute the natural join under bag semantics: each compatible pair of an occurrence in the
left input and an occurrence in the right input yields exactly one output occurrence, and
nothing is deduplicated.

The specification `occurrenceJoin` is the natural join of multisets of tuples (a function on
multisets of untyped tuples, not a type of bag relations). Its multiplicities are counts of
producing pairs (`count_occurrenceJoin`); for inputs over `S` and `S'` they are products of the
multiplicities of the restrictions (`count_occurrenceJoin_of_isOver`), and zero off `S ∪ S'`
(`count_occurrenceJoin_of_not_isOver`). Each operator's output, as a multiset, equals
`occurrenceJoin` of its inputs under the hypotheses of its set-semantics theorem; the
`count_*_of_isOver` theorems state the product law per operator on lists.

## References

* A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition,
  McGraw-Hill, 2019, Chapter 15 (Query Processing): nested-loop join, block nested-loop join,
  merge join and hash join.

The Lean definitions and proofs here are original.
-/

@[expose] public section

namespace Cslib.Databases

open Tuple

/-! ### Occurrence semantics of the natural join -/

/-- **Natural join of multisets of tuples (occurrence semantics).** For multisets `r` and `s`
of tuples, every pair of an occurrence of `t` in `r` and an occurrence of `u` in `s` with `t`
and `u` compatible contributes one occurrence of `merge t u`; nothing is deduplicated. This is
the multiplicity specification of the physical join operators on untyped tuples, not a type
of bag relations. Deciding compatibility needs `[Fintype A]` and `[DecidableEq D]`. -/
def occurrenceJoin {A D : Type*} [Fintype A] [DecidableEq D] (r s : Multiset (Tuple A D)) :
    Multiset (Tuple A D) :=
  ((r ×ˢ s).filter fun p => Compatible p.1 p.2).map fun p => merge p.1 p.2

/-- **Multiplicities in the occurrence join, untyped tuples.** For all multisets `r` and `s`
of tuples and every tuple `w`, the multiplicity of `w` in `occurrenceJoin r s` is the number of
pairs of occurrences `(t, u)` in `r ×ˢ s` with `t` and `u` compatible and `merge t u = w`. No
schema hypothesis is needed. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem count_occurrenceJoin {A D : Type*} [Fintype A] [DecidableEq D]
    (r s : Multiset (Tuple A D)) (w : Tuple A D) :
    (occurrenceJoin r s).count w =
      Multiset.card ((r ×ˢ s).filter fun p => Compatible p.1 p.2 ∧ merge p.1 p.2 = w) := by
  unfold occurrenceJoin
  rw [Multiset.count_map, Multiset.filter_filter]
  congr 1
  refine Multiset.filter_congr fun p _ => ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm, h1⟩

/-- **The occurrence join refines the natural join.** For all multisets `r` and `s` of tuples,
the set of tuples of `occurrenceJoin r s` is the natural join of the sets of tuples of `r` and
`s`. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem occurrenceJoin_toFinset {A D : Type*} [Fintype A] [DecidableEq D]
    (r s : Multiset (Tuple A D)) :
    (occurrenceJoin r s).toFinset = join r.toFinset s.toFinset := by
  ext x
  simp only [occurrenceJoin, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter,
    Multiset.mem_product, mem_join]
  constructor
  · rintro ⟨⟨t, u⟩, ⟨⟨ht, hu⟩, hcomp⟩, rfl⟩
    exact ⟨t, ht, u, hu, hcomp, rfl⟩
  · rintro ⟨t, ht, u, hu, hcomp, rfl⟩
    exact ⟨(t, u), ⟨⟨ht, hu⟩, hcomp⟩, rfl⟩

/-- **Multiplicities in a product of multisets.** For multisets `r` and `s`, the multiplicity
of the pair `(a, b)` in `r ×ˢ s` is the product of the multiplicity of `a` in `r` and the
multiplicity of `b` in `s`. Needs `[DecidableEq α]` and `[DecidableEq β]`. -/
private theorem count_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : Multiset α) (s : Multiset β) (a : α) (b : β) :
    (r ×ˢ s).count (a, b) = r.count a * s.count b := by
  refine Multiset.induction_on r ?_ ?_
  · simp
  · intro x r ih
    rw [Multiset.cons_product, Multiset.count_add, ih, Multiset.count_cons,
      Multiset.count_map]
    by_cases hxa : x = a
    · rw [hxa]
      have hfil : s.filter (fun y => (a, b) = (a, y)) = s.filter fun y => b = y := by
        apply Multiset.filter_congr
        intro y _
        simp
      rw [hfil, ← Multiset.count_eq_card_filter_eq, ite_eq_left rfl, Nat.add_mul,
        Nat.one_mul, Nat.add_comm]
    · have hfil : s.filter (fun y => (a, b) = (x, y)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro y _ hcon
        rw [Prod.mk.injEq] at hcon
        exact hxa hcon.1.symm
      have hax : a ≠ x := fun h => hxa h.symm
      rw [hfil]
      simp [hax]

/-- **Restrictions of a tuple over `S ∪ S'` are compatible and merge back to it.** If `w` is
over `S ∪ S'`, then `w.restrict S` and `w.restrict S'` are compatible and their merge is `w`.
Needs `[DecidableEq A]`. -/
private theorem compatible_restrict_merge {A D : Type*} [DecidableEq A] {S S' : Finset A}
    {w : Tuple A D} (hw : w.IsOver (S ∪ S')) :
    Compatible (w.restrict S) (w.restrict S') ∧
      merge (w.restrict S) (w.restrict S') = w := by
  refine ⟨fun a => ?_, ?_⟩
  · by_cases ha : a ∈ S <;> by_cases ha' : a ∈ S' <;> simp [ha, ha']
  · funext a
    by_cases ha : a ∈ S
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hw a).2 (Finset.mem_union_left _ ha))
      simp [merge, ha, hx]
    · by_cases ha' : a ∈ S'
      · simp [merge, ha, ha']
      · have hnone : w a = none := by
          simpa [Option.not_isSome_iff_eq_none] using mt (hw a).1 (by simp [ha, ha'])
        simp [merge, ha, ha', hnone]

/-- **Product law for exact-schema inputs.** If every tuple of `r` is over the schema `S`, every
tuple of `s` is over the schema `S'`, and the tuple `w` is over `S ∪ S'`, then the multiplicity
of `w` in `occurrenceJoin r s` is the multiplicity of `w.restrict S` in `r` times the
multiplicity of `w.restrict S'` in `s`. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`. -/
theorem count_occurrenceJoin_of_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {r s : Multiset (Tuple A D)} (hr : ∀ t ∈ r, t.IsOver S)
    (hs : ∀ u ∈ s, u.IsOver S') {w : Tuple A D} (hw : w.IsOver (S ∪ S')) :
    (occurrenceJoin r s).count w = r.count (w.restrict S) * s.count (w.restrict S') := by
  rw [count_occurrenceJoin]
  obtain ⟨hcompat, hmerge⟩ := compatible_restrict_merge hw
  have hfil : ((r ×ˢ s).filter fun p => Compatible p.1 p.2 ∧ merge p.1 p.2 = w) =
      (r ×ˢ s).filter fun p => (w.restrict S, w.restrict S') = p := by
    apply Multiset.filter_congr
    intro p hp
    rw [Multiset.mem_product] at hp
    obtain ⟨ht, hu⟩ := hp
    constructor
    · rintro ⟨hcomp, hmer⟩
      have e1 : w.restrict S = p.1 := by
        have h : (merge p.1 p.2).restrict S = p.1 :=
          Tuple.restrict_merge_left (hr p.1 ht)
        rwa [hmer] at h
      have e2 : w.restrict S' = p.2 := by
        have h : (merge p.1 p.2).restrict S' = p.2 :=
          Tuple.restrict_merge_right (hs p.2 hu) hcomp
        rwa [hmer] at h
      exact Prod.ext e1 e2
    · intro h
      subst h
      exact ⟨hcompat, hmerge⟩
  rw [hfil, ← Multiset.count_eq_card_filter_eq, count_product]

/-- **No malformed output tuples.** If every tuple of `r` is over the schema `S` and every tuple
of `s` is over the schema `S'`, then a tuple `w` that is not over `S ∪ S'` has multiplicity
zero in `occurrenceJoin r s`. Needs `[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_occurrenceJoin_of_not_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {r s : Multiset (Tuple A D)} (hr : ∀ t ∈ r, t.IsOver S)
    (hs : ∀ u ∈ s, u.IsOver S') {w : Tuple A D} (hw : ¬ w.IsOver (S ∪ S')) :
    (occurrenceJoin r s).count w = 0 := by
  rw [count_occurrenceJoin, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro p hp hcon
  rw [Multiset.mem_product] at hp
  obtain ⟨ht, hu⟩ := hp
  obtain ⟨-, hmer⟩ := hcon
  apply hw
  rw [← hmer]
  exact Tuple.isOver_merge (hr p.1 ht) (hs p.2 hu)

/-- **The occurrence join distributes over sums on the left.** For multisets `r`, `r'` and
`s` of tuples, joining `r + r'` with `s` is the sum of the separate joins. Needs `[Fintype A]`
and `[DecidableEq D]`. -/
private theorem occurrenceJoin_add_left {A D : Type*} [Fintype A] [DecidableEq D]
    (r r' s : Multiset (Tuple A D)) :
    occurrenceJoin (r + r') s = occurrenceJoin r s + occurrenceJoin r' s := by
  unfold occurrenceJoin
  rw [Multiset.add_product, Multiset.filter_add, Multiset.map_add]

/-- **The occurrence join distributes over sums on the right.** For multisets `r`, `s` and `s'`
of tuples, joining `r` with `s + s'` is the sum of the separate joins. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
private theorem occurrenceJoin_add_right {A D : Type*} [Fintype A] [DecidableEq D]
    (r s s' : Multiset (Tuple A D)) :
    occurrenceJoin r (s + s') = occurrenceJoin r s + occurrenceJoin r s' := by
  unfold occurrenceJoin
  rw [Multiset.product_add, Multiset.filter_add, Multiset.map_add]

/-- **The occurrence join vanishes when no pair is compatible.** If no tuple of `r` is
compatible with any tuple of `s`, the occurrence join is empty. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
private theorem occurrenceJoin_eq_zero {A D : Type*} [Fintype A] [DecidableEq D]
    {r s : Multiset (Tuple A D)} (h : ∀ t ∈ r, ∀ u ∈ s, ¬ Compatible t u) :
    occurrenceJoin r s = 0 := by
  unfold occurrenceJoin
  have hempty : ((r ×ˢ s).filter fun p => Compatible p.1 p.2) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro p hp hcomp
    rw [Multiset.mem_product] at hp
    exact h p.1 hp.1 p.2 hp.2 hcomp
  rw [hempty, Multiset.map_zero]

/-! ### The physical operators compute the occurrence join -/

/-- **Nested-loop join computes the occurrence join (bag semantics).** For all lists `r` and
`s` of tuples, the multiset of output tuples of `nestedLoopJoin r s` is `occurrenceJoin r s`:
one output occurrence per compatible pair of input occurrences. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem coe_nestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D] (r s : List (Tuple A D)) :
    (nestedLoopJoin r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  induction r with
  | nil =>
      simp [nestedLoopJoin, occurrenceJoin]
  | cons t r ih =>
      have hhead : nestedLoopJoin (t :: r) s =
          (s.filter fun u => decide (Compatible t u)).map (fun u => merge t u) ++
            nestedLoopJoin r s := by
        simp only [nestedLoopJoin, List.flatMap_cons]
      rw [hhead, ← Multiset.coe_add, ih]
      unfold occurrenceJoin
      rw [← Multiset.cons_coe, Multiset.cons_product, Multiset.filter_add,
        Multiset.map_add]
      congr 1
      rw [← Multiset.map_coe, ← Multiset.filter_coe, Multiset.filter_map]
      have hF : Multiset.filter ((fun p => Compatible p.1 p.2) ∘ Prod.mk t) ↑s =
          Multiset.filter (fun u => Compatible t u) ↑s :=
        Multiset.filter_congr fun u _ => Iff.rfl
      rw [hF, Multiset.map_map]
      have hfg : (fun u => merge t u) = (fun p => merge p.1 p.2) ∘ Prod.mk t := by
        funext u
        rfl
      rw [hfg]

/-- **Block nested-loop join over a single outer block.** For a block `rb` and a list `ss`
of inner blocks, the multiset of output tuples of joining `rb` with each block of `ss` is the
occurrence join of `rb` with the concatenated inner input `ss.flatten`. Needs `[Fintype A]`
and `[DecidableEq D]`. -/
private theorem coe_blockNestedLoopJoin_single {A D : Type*} [Fintype A] [DecidableEq D]
    (rb : List (Tuple A D)) (ss : List (List (Tuple A D))) :
    ((ss.flatMap fun sb => nestedLoopJoin rb sb : List (Tuple A D)) :
      Multiset (Tuple A D)) = occurrenceJoin rb ss.flatten := by
  induction ss with
  | nil =>
      simp only [List.flatMap_nil, Multiset.coe_nil, List.flatten_nil, occurrenceJoin,
        Multiset.product_zero, Multiset.filter_zero, Multiset.map_zero]
  | cons sb ss ih =>
      have hflat : ((sb :: ss).flatMap fun sb => nestedLoopJoin rb sb) =
          nestedLoopJoin rb sb ++ (ss.flatMap fun sb => nestedLoopJoin rb sb) := by
        simp only [List.flatMap_cons]
      rw [hflat, ← Multiset.coe_add, coe_nestedLoopJoin, ih, List.flatten_cons,
        ← Multiset.coe_add, occurrenceJoin_add_right]

/-- **Block nested-loop join computes the occurrence join (bag semantics), for every partition
of the inputs into blocks.** For all lists of blocks `rs` and `ss`, the multiset of output
tuples is the occurrence join of the concatenated inputs `rs.flatten` and `ss.flatten`. No
hypothesis on block sizes is needed. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem coe_blockNestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D]
    (rs ss : List (List (Tuple A D))) :
    (blockNestedLoopJoin rs ss : Multiset (Tuple A D)) = occurrenceJoin rs.flatten ss.flatten := by
  induction rs with
  | nil =>
      simp [blockNestedLoopJoin, occurrenceJoin]
  | cons rb rs ih =>
      have hhead : blockNestedLoopJoin (rb :: rs) ss =
          (ss.flatMap fun sb => nestedLoopJoin rb sb) ++ blockNestedLoopJoin rs ss := by
        simp only [blockNestedLoopJoin, List.flatMap_cons]
      rw [hhead, ← Multiset.coe_add, ih, List.flatten_cons, ← Multiset.coe_add,
        occurrenceJoin_add_left, coe_blockNestedLoopJoin_single]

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

/-- The merge-join auxiliary function computes the occurrence join when the fuel covers both
inputs, both inputs are sorted by `key`, and `key` is a join key for them. Needs
`[Fintype A]`, `[DecidableEq D]` and a linear order on the key type `κ`. -/
private theorem coe_mergeJoinAux {A D κ : Type*} [Fintype A] [DecidableEq D]
    [LinearOrder κ] {key : Tuple A D → κ} (n : ℕ) (r s : List (Tuple A D))
    (hn : r.length + s.length ≤ n)
    (hr : r.Pairwise (fun t t' => key t ≤ key t'))
    (hs : s.Pairwise (fun u u' => key u ≤ key u'))
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (mergeJoinAux key n r s : Multiset (Tuple A D)) =
      occurrenceJoin (r : Multiset (Tuple A D)) (s : Multiset (Tuple A D)) := by
  induction n generalizing r s with
  | zero =>
    have hr0 : r = [] := List.length_eq_zero_iff.mp (by omega)
    have hs0 : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst hr0
    subst hs0
    simp [mergeJoinAux, occurrenceJoin]
  | succ n ih =>
    cases r with
    | nil =>
      simp [mergeJoinAux, occurrenceJoin]
    | cons t r =>
      cases s with
      | nil =>
        simp [mergeJoinAux, occurrenceJoin]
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
          rw [ih r (u :: s) hn' hr' hs hkey']
          have hsplit : (↑(t :: r) : Multiset (Tuple A D)) = ↑[t] + ↑r := by
            simp
          have hvan : occurrenceJoin (↑[t] : Multiset (Tuple A D)) ↑(u :: s) = 0 := by
            apply occurrenceJoin_eq_zero
            intro t' ht' u' hu' hcomp
            simp only [Multiset.mem_coe, List.mem_singleton] at ht'
            rw [ht'] at hcomp
            rw [Multiset.mem_coe] at hu'
            have hkeq := hkey t (List.mem_cons.mpr (Or.inl rfl)) u' hu' hcomp
            have hle : key u ≤ key u' := pairwise_head_le hs hu'
            have hlt' : key t < key u' := lt_of_lt_of_le hlt hle
            rw [hkeq] at hlt'
            exact lt_irrefl _ hlt'
          rw [hsplit, occurrenceJoin_add_left, hvan, Multiset.zero_add]
        · by_cases hgt : key u < key t
          · simp only [ite_eq_right hlt, ite_eq_left hgt]
            have hs' : s.Pairwise fun u u' => key u ≤ key u' := (List.pairwise_cons.mp hs).2
            have hn' : (t :: r).length + s.length ≤ n := by
              simp only [List.length_cons] at hn ⊢
              omega
            have hkey' : ∀ t' ∈ t :: r, ∀ u' ∈ s, Compatible t' u' → key t' = key u' :=
              fun t' ht' u' hu' h => hkey t' ht' u' (List.mem_cons_of_mem u hu') h
            rw [ih (t :: r) s hn' hr hs' hkey']
            have hsplit : (↑(u :: s) : Multiset (Tuple A D)) = ↑[u] + ↑s := by
              simp
            have hvan : occurrenceJoin (↑(t :: r) : Multiset (Tuple A D)) ↑[u] = 0 := by
              apply occurrenceJoin_eq_zero
              intro t' ht' u' hu' hcomp
              simp only [Multiset.mem_coe, List.mem_singleton] at hu'
              rw [hu'] at hcomp
              rw [Multiset.mem_coe] at ht'
              have hkeq := hkey t' ht' u (List.mem_cons.mpr (Or.inl rfl)) hcomp
              have hle : key t ≤ key t' := pairwise_head_le hr ht'
              have hlt' : key u < key t' := lt_of_lt_of_le hgt hle
              rw [← hkeq] at hlt'
              exact lt_irrefl _ hlt'
            rw [hsplit, occurrenceJoin_add_right, hvan, Multiset.zero_add]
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
            have hIH := ih _ _ hn' hd1ord hd2ord hkey'
            rw [← Multiset.coe_add, coe_nestedLoopJoin, hIH]
            have hsplit1 : ↑((t :: r).takeWhile fun x => decide (key x = key t)) +
                  ↑((t :: r).dropWhile fun x => decide (key x = key t)) =
                (↑(t :: r) : Multiset (Tuple A D)) := by
              rw [Multiset.coe_add, happ1]
            have hsplit2 : ↑((u :: s).takeWhile fun y => decide (key y = key t)) +
                  ↑((u :: s).dropWhile fun y => decide (key y = key t)) =
                (↑(u :: s) : Multiset (Tuple A D)) := by
              rw [Multiset.coe_add, happ2]
            rw [← hsplit1, ← hsplit2, occurrenceJoin_add_left, occurrenceJoin_add_right,
              occurrenceJoin_add_right]
            have hge1 : ∀ y ∈ t :: r, key t ≤ key y := fun y hy => pairwise_head_le hr hy
            have hge2 : ∀ y ∈ u :: s, key t ≤ key y := by
              intro y hy
              rw [hke]
              exact pairwise_head_le hs hy
            have hvan1 : occurrenceJoin
                (↑((t :: r).takeWhile fun x => decide (key x = key t)) :
                  Multiset (Tuple A D))
                ↑((u :: s).dropWhile fun y => decide (key y = key t)) = 0 := by
              apply occurrenceJoin_eq_zero
              intro t' ht' u' hu' hcomp
              rw [Multiset.mem_coe] at ht' hu'
              have e1 : key t' = key t := key_eq_of_mem_takeWhile ht'
              have e2 : key u' ≠ key t := key_ne_of_mem_dropWhile hs hge2 hu'
              have e3 : key t' = key u' := hkey t' (hsubg1 ht') u' (hsubd2 hu') hcomp
              rw [e3] at e1
              exact e2 e1
            have hvan2 : occurrenceJoin
                (↑((t :: r).dropWhile fun x => decide (key x = key t)) :
                  Multiset (Tuple A D))
                ↑((u :: s).takeWhile fun y => decide (key y = key t)) = 0 := by
              apply occurrenceJoin_eq_zero
              intro t' ht' u' hu' hcomp
              rw [Multiset.mem_coe] at ht' hu'
              have e1 : key t' ≠ key t := key_ne_of_mem_dropWhile hr hge1 ht'
              have e2 : key u' = key t := key_eq_of_mem_takeWhile hu'
              have e3 : key t' = key u' := hkey t' (hsubd1 ht') u' (hsubg2 hu') hcomp
              rw [← e3] at e2
              exact e1 e2
            rw [hvan1, hvan2, Multiset.add_zero, Multiset.zero_add]

/-- **Merge join computes the occurrence join (bag semantics).** Hypotheses: a linear order on
the key type `κ`; both inputs sorted by `key` (`hr`, `hs`, as `List.Pairwise` of `≤` on keys);
and `key` is a join key for these inputs (`hkey`): compatible tuples of `r` and `s` have equal
keys. Every compatible pair of input occurrences, duplicates within equal-key groups included,
yields exactly one output occurrence. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem coe_mergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hr : r.Pairwise fun t t' => key t ≤ key t') (hs : s.Pairwise fun u u' => key u ≤ key u')
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (mergeJoin key r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  unfold mergeJoin
  exact coe_mergeJoinAux _ _ _ le_rfl hr hs hkey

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

/-- **Sort-merge join computes the occurrence join (bag semantics).** Hypotheses: a linear
order on the key type `κ`, and `key` is a join key for the inputs (`hkey`): compatible tuples
of `r` and `s` have equal keys. The inputs need not be sorted. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem coe_sortMergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (sortMergeJoin key r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  unfold sortMergeJoin
  have hperm1 : (r.mergeSort fun t t' => decide (key t ≤ key t')).Perm r :=
    List.mergeSort_perm _ _
  have hperm2 : (s.mergeSort fun u u' => decide (key u ≤ key u')).Perm s :=
    List.mergeSort_perm _ _
  have hcoe1 : ((r.mergeSort fun t t' => decide (key t ≤ key t') : List (Tuple A D)) :
      Multiset (Tuple A D)) = ↑r :=
    Multiset.coe_eq_coe.mpr hperm1
  have hcoe2 : ((s.mergeSort fun u u' => decide (key u ≤ key u') : List (Tuple A D)) :
      Multiset (Tuple A D)) = ↑s :=
    Multiset.coe_eq_coe.mpr hperm2
  have hkey' : ∀ t ∈ (r.mergeSort fun t t' => decide (key t ≤ key t')),
      ∀ u ∈ (s.mergeSort fun u u' => decide (key u ≤ key u')),
      Compatible t u → key t = key u :=
    fun t ht u hu h => hkey t (hperm1.mem_iff.mp ht) u (hperm2.mem_iff.mp hu) h
  have hmain := coe_mergeJoin (pairwise_mergeSort_key r) (pairwise_mergeSort_key s) hkey'
  rw [hmain, hcoe1, hcoe2]

/-- **Sort-merge join of relations on their common attributes (bag semantics).** If every
tuple of the list `r` is over the schema `S` and every tuple of the list `s` is over the schema
`S'`, then sort-merge join with the key `enc (t.restrict (S ∩ S'))`, for any map `enc` into a
linear order `κ`, computes the occurrence join. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`. -/
theorem coe_sortMergeJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] [LinearOrder κ] {S S' : Finset A} (enc : Tuple A D → κ)
    {r s : List (Tuple A D)} (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (sortMergeJoin (fun t => enc (t.restrict (S ∩ S'))) r s : Multiset (Tuple A D)) =
      occurrenceJoin r s := by
  apply coe_sortMergeJoin
  intro t ht u hu hcomp
  have h := Tuple.restrict_inter_eq_of_compatible (hr t (List.mem_toFinset.mpr ht))
    (hs u (List.mem_toFinset.mpr hu)) hcomp
  simp only [h]

/-- **The occurrence join with an empty left input is empty.** For every multiset `s` of
tuples, joining the empty multiset with `s` gives the empty multiset. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
private theorem occurrenceJoin_zero_left {A D : Type*} [Fintype A] [DecidableEq D]
    (s : Multiset (Tuple A D)) : occurrenceJoin 0 s = 0 := by
  unfold occurrenceJoin
  rw [Multiset.zero_product, Multiset.filter_zero, Multiset.map_zero]

/-- **Splitting the occurrence join by a predicate on the right.** For multisets `R` and `T`
of tuples and a decidable predicate `p`, joining `R` with `T` is the sum of joining `R` with
the tuples of `T` satisfying `p` and with those not satisfying `p`. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
private theorem occurrenceJoin_filter_split {A D : Type*} [Fintype A] [DecidableEq D]
    (R T : Multiset (Tuple A D)) (p : Tuple A D → Prop) [DecidablePred p] :
    occurrenceJoin R T =
      occurrenceJoin R (T.filter p) + occurrenceJoin R (T.filter fun u => ¬ p u) := by
  calc occurrenceJoin R T
      = occurrenceJoin R (T.filter p + T.filter fun u => ¬ p u) := by
          rw [Multiset.filter_add_not]
    _ = occurrenceJoin R (T.filter p) + occurrenceJoin R (T.filter fun u => ¬ p u) :=
          occurrenceJoin_add_right _ _ _

/-- **Splitting off one partition from the remaining input.** If the partition index `i`
is not in the list `is`, then filtering `r` to the partitions outside `is` splits, as a
multiset, into partition `i` and the partitions outside `i :: is`. -/
private theorem filter_notMem_split {A D κ : Type*} {m : ℕ}
    {key : Tuple A D → κ} (h : κ → Fin m) (r : List (Tuple A D)) {i : Fin m}
    {is : List (Fin m)} (hni : i ∉ is) :
    (↑(r.filter fun t => decide (h (key t) ∉ is)) : Multiset (Tuple A D)) =
      ↑(r.filter fun t => decide (h (key t) = i)) +
        ↑(r.filter fun t => decide (h (key t) ∉ i :: is)) := by
  have hadd := Multiset.filter_add_not (fun t : Tuple A D => h (key t) = i)
    (↑(r.filter fun t => decide (h (key t) ∉ is)))
  rw [← hadd]
  congr 1
  · rw [Multiset.filter_coe, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro t _
    by_cases hd : decide (h (key t) = i) = true
    · have hPt : h (key t) = i := of_decide_eq_true hd
      have hdQ : decide (h (key t) ∉ is) = true :=
        decide_eq_true (by rw [hPt]; exact hni)
      simp [hd, hdQ]
    · simp [hd]
  · rw [Multiset.filter_coe, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro t _
    by_cases hPt : h (key t) = i <;> by_cases hmem : h (key t) ∈ is <;>
      simp [hPt, hmem, List.mem_cons]

/-- **Hash join over a list of partitions, with the remaining input.** For a list `is` of
pairwise distinct partition indices, joining the partitions of `r` indexed by `is` (each by
nested loops against the same partition of `s`) together with the occurrence join of the rest
of `r` (the partitions outside `is`) with `s` gives the occurrence join of `r` with `s`.
Hypothesis `hkey`: `key` is a join key for `r` and `s`. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
private theorem hashJoin_accum {A D κ : Type*} [Fintype A] [DecidableEq D] {m : ℕ}
    {key : Tuple A D → κ} (h : κ → Fin m) (r s : List (Tuple A D))
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) (is : List (Fin m))
    (hnod : is.Nodup) :
    ((is.flatMap fun i => nestedLoopJoin
        (r.filter fun t => decide (h (key t) = i))
        (s.filter fun u => decide (h (key u) = i)) : List (Tuple A D)) :
      Multiset (Tuple A D)) +
      occurrenceJoin (r.filter fun t => decide (h (key t) ∉ is) : Multiset (Tuple A D))
        (s : Multiset (Tuple A D)) =
      occurrenceJoin (r : Multiset (Tuple A D)) (s : Multiset (Tuple A D)) := by
  induction is with
  | nil =>
      have hempty : r.filter (fun t => decide (h (key t) ∉ ([] : List (Fin m)))) = r := by
        have htrue : ∀ t ∈ r, decide (h (key t) ∉ ([] : List (Fin m))) = true := by
          intro t _
          simp
        rw [List.filter_congr htrue, List.filter_true]
      simp only [List.flatMap_nil, Multiset.coe_nil, hempty, Multiset.zero_add]
  | cons i is ih =>
      obtain ⟨hni, hnod'⟩ := List.nodup_cons.mp hnod
      have hhead : ((i :: is).flatMap fun i => nestedLoopJoin
          (r.filter fun t => decide (h (key t) = i))
          (s.filter fun u => decide (h (key u) = i))) =
          nestedLoopJoin (r.filter fun t => decide (h (key t) = i))
            (s.filter fun u => decide (h (key u) = i)) ++
            (is.flatMap fun i => nestedLoopJoin
              (r.filter fun t => decide (h (key t) = i))
              (s.filter fun u => decide (h (key u) = i))) := by
        simp only [List.flatMap_cons]
      have hfsplit := filter_notMem_split (key := key) h r hni
      have ih' := ih hnod'
      rw [hhead, ← Multiset.coe_add, ← ih']
      rw [hfsplit, occurrenceJoin_add_left]
      have hone : (↑(nestedLoopJoin
          (r.filter fun t => decide (h (key t) = i))
          (s.filter fun u => decide (h (key u) = i))) : Multiset (Tuple A D)) =
          occurrenceJoin (r.filter fun t => decide (h (key t) = i) : Multiset (Tuple A D))
            (s : Multiset (Tuple A D)) := by
        have hsplitS := occurrenceJoin_filter_split
          (↑(r.filter fun t => decide (h (key t) = i)) : Multiset (Tuple A D)) (↑s)
          (fun u : Tuple A D => h (key u) = i)
        rw [hsplitS]
        have hvan : occurrenceJoin
            (r.filter fun t => decide (h (key t) = i) : Multiset (Tuple A D))
            (Multiset.filter (fun u => ¬(h (key u) = i)) (↑s)) = 0 := by
          apply occurrenceJoin_eq_zero
          intro t ht u hu hcomp
          simp only [Multiset.mem_coe, List.mem_filter] at ht
          simp only [Multiset.mem_filter, Multiset.mem_coe] at hu
          obtain ⟨htr, hti⟩ := ht
          obtain ⟨hus, hui⟩ := hu
          have hti' : h (key t) = i := of_decide_eq_true hti
          have hkeq := hkey t htr u hus hcomp
          rw [hkeq] at hti'
          exact hui hti'
        rw [hvan, Multiset.add_zero, Multiset.filter_coe, ← coe_nestedLoopJoin]
      rw [hone, add_assoc, add_left_comm]

/-- **Hash join computes the occurrence join (bag semantics), for every partitioning
function.** Hypothesis: `key` is a join key for the inputs (`hkey`): compatible tuples of `r`
and `s` have equal keys. The number of partitions `m` and the function `h` are arbitrary
(collisions allowed); each compatible pair of input occurrences is emitted in exactly one
partition. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem coe_hashJoin {A D κ : Type*} [Fintype A] [DecidableEq D] {m : ℕ}
    {key : Tuple A D → κ} (h : κ → Fin m) {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (hashJoin key h r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  unfold hashJoin
  have hmain := hashJoin_accum (key := key) h r s hkey (List.finRange m)
    (List.nodup_finRange m)
  have hempty : r.filter (fun t => decide (h (key t) ∉ List.finRange m)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t _
    have hmem : h (key t) ∈ List.finRange m := List.mem_finRange _
    simp [hmem]
  rw [hempty, Multiset.coe_nil, occurrenceJoin_zero_left, Multiset.add_zero] at hmain
  exact hmain

/-- **Hash join of relations on their common attributes (bag semantics).** If every tuple of
the list `r` is over the schema `S` and every tuple of the list `s` is over the schema `S'`,
then hash join with the key `enc (t.restrict (S ∩ S'))`, for any map `enc` and any
partitioning function `h`, computes the occurrence join. Needs `[Fintype A]`,
`[DecidableEq A]` and `[DecidableEq D]`. -/
theorem coe_hashJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {m : ℕ} {S S' : Finset A} (enc : Tuple A D → κ) (h : κ → Fin m) {r s : List (Tuple A D)}
    (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (hashJoin (fun t => enc (t.restrict (S ∩ S'))) h r s : Multiset (Tuple A D)) =
      occurrenceJoin r s := by
  apply coe_hashJoin
  intro t ht u hu hcomp
  have hrr := Tuple.restrict_inter_eq_of_compatible (hr t (List.mem_toFinset.mpr ht))
    (hs u (List.mem_toFinset.mpr hu)) hcomp
  simp only [hrr]

/-! ### Output multiplicities on exact-schema inputs -/

/-- **Multiplicities of nested-loop join.** If the tuples of `r` are over `S`, those of `s`
over `S'`, and `w` is over `S ∪ S'`, then the number of occurrences of `w` in the output is
`r.count (w.restrict S) * s.count (w.restrict S')`. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`. -/
theorem count_nestedLoopJoin_of_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {r s : List (Tuple A D)} (hr : IsOver S r.toFinset)
    (hs : IsOver S' s.toFinset) {w : Tuple A D} (hw : w.IsOver (S ∪ S')) :
    (nestedLoopJoin r s).count w = r.count (w.restrict S) * s.count (w.restrict S') := by
  simp only [← Multiset.coe_count]
  rw [coe_nestedLoopJoin]
  exact count_occurrenceJoin_of_isOver
    (fun t ht => hr t (List.mem_toFinset.mpr (Multiset.mem_coe.mp ht)))
    (fun u hu => hs u (List.mem_toFinset.mpr (Multiset.mem_coe.mp hu))) hw

/-- **Multiplicities of block nested-loop join, for every partition into blocks.** If the
tuples of `rs.flatten` are over `S`, those of `ss.flatten` over `S'`, and `w` is over `S ∪ S'`,
then the number of occurrences of `w` in the output is the product of the numbers of
occurrences of `w.restrict S` in `rs.flatten` and of `w.restrict S'` in `ss.flatten`. Needs
`[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_blockNestedLoopJoin_of_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {rs ss : List (List (Tuple A D))}
    (hr : IsOver S rs.flatten.toFinset) (hs : IsOver S' ss.flatten.toFinset) {w : Tuple A D}
    (hw : w.IsOver (S ∪ S')) :
    (blockNestedLoopJoin rs ss).count w =
      rs.flatten.count (w.restrict S) * ss.flatten.count (w.restrict S') := by
  simp only [← Multiset.coe_count]
  rw [coe_blockNestedLoopJoin]
  exact count_occurrenceJoin_of_isOver
    (fun t ht => hr t (List.mem_toFinset.mpr (Multiset.mem_coe.mp ht)))
    (fun u hu => hs u (List.mem_toFinset.mpr (Multiset.mem_coe.mp hu))) hw

/-- **Multiplicities of sort-merge join on the common attributes.** If the tuples of `r` are
over `S`, those of `s` over `S'`, and `w` is over `S ∪ S'`, then with the key
`enc (t.restrict (S ∩ S'))`, for any `enc` into a linear order `κ`, the number of occurrences
of `w` in the output is `r.count (w.restrict S) * s.count (w.restrict S')`. Needs
`[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_sortMergeJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] [LinearOrder κ] {S S' : Finset A} (enc : Tuple A D → κ)
    {r s : List (Tuple A D)} (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset)
    {w : Tuple A D} (hw : w.IsOver (S ∪ S')) :
    (sortMergeJoin (fun t => enc (t.restrict (S ∩ S'))) r s).count w =
      r.count (w.restrict S) * s.count (w.restrict S') := by
  simp only [← Multiset.coe_count]
  rw [coe_sortMergeJoin_of_isOver enc hr hs]
  exact count_occurrenceJoin_of_isOver
    (fun t ht => hr t (List.mem_toFinset.mpr (Multiset.mem_coe.mp ht)))
    (fun u hu => hs u (List.mem_toFinset.mpr (Multiset.mem_coe.mp hu))) hw

/-- **Multiplicities of hash join on the common attributes.** If the tuples of `r` are over
`S`, those of `s` over `S'`, and `w` is over `S ∪ S'`, then with the key
`enc (t.restrict (S ∩ S'))`, for any `enc` and any partitioning function `h`, the number of
occurrences of `w` in the output is `r.count (w.restrict S) * s.count (w.restrict S')`. Needs
`[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_hashJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {m : ℕ} {S S' : Finset A} (enc : Tuple A D → κ) (h : κ → Fin m) {r s : List (Tuple A D)}
    (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) {w : Tuple A D}
    (hw : w.IsOver (S ∪ S')) :
    (hashJoin (fun t => enc (t.restrict (S ∩ S'))) h r s).count w =
      r.count (w.restrict S) * s.count (w.restrict S') := by
  simp only [← Multiset.coe_count]
  rw [coe_hashJoin_of_isOver enc h hr hs]
  exact count_occurrenceJoin_of_isOver
    (fun t ht => hr t (List.mem_toFinset.mpr (Multiset.mem_coe.mp ht)))
    (fun u hu => hs u (List.mem_toFinset.mpr (Multiset.mem_coe.mp hu))) hw

end Cslib.Databases
