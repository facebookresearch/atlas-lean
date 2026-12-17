/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Impedance of a bag of nodes and recursive balanced cuts

Let `w : V → V → K` be edge weights on a finite set of nodes `V`, with values in a linearly
ordered field `K`. The cut of a bag `A ⊆ V` is `c(A) = ∑_{u ∈ A} ∑_{v ∉ A} w u v`. A crusade
from `A` to `B` is a sequence of bags `A = p₀ ⊇ p₁ ⊇ ⋯ ⊇ pₖ = B` that removes one node at a
time, its width `z(p)` is the largest of `0` and the cuts of its bags (the largest cut of its bags
when `B = ∅`), the impedance `δ(A)` is the least width of a crusade from `A` to `∅`, and the
cutwidth is `𝒲 = δ(V)`.

A recursive balanced-cut algorithm splits a bag into two parts, recurses on each part, and removes
the nodes of the first part before those of the second; its recursion tree is a `SplitTree`. For
nonnegative weights and `0 ≤ β`, if the splits of the tree are disjoint and every split of a bag
`B` into `L` and `R` has `cutIn w B R ≤ β * minBisection w B`, the crusade of the tree from its
bag `A` has width at most `(1 + depth * β) * δ(A)`; a tree with disjoint `1/3`-balanced splits
has depth at most `log_{3/2} k` for `k = |A|`. A balanced-cut step within `a log k` of the
minimum bisection thus gives the `O(log² k)` approximation of the impedance of Yi, Shan, Wang,
Paré and Johansson (Theorem 2).

## Main definitions

* `cut`, `cutIn`: the cut of a bag, and the cut of a part inside a bag.
* `IsCrusade`, `crusadeOf`, `width`: crusades, the crusade that removes the nodes of a list in
  order, and the width of a sequence of bags.
* `orderings`, `impedance`, `cutwidth`, `minBisection`.
* `SplitTree` with `support`, `order`, `depth`, `IsDisjoint` and `AllSplits`.

## Main results

* `isCrusade_iff`: the crusades from `A` to `∅` are the sequences `crusadeOf l` for the orderings
  `l` of `A`; `impedance_le_width` and `exists_isCrusade_width_eq_impedance`: `δ(A)` is the least
  width of a crusade from `A` to `∅`; `cut_le_impedance`: `c(A) ≤ δ(A)`.
* `impedance_le_impedance_add_cut`, `impedance_le_cutwidth_add_cut`: for nonnegative weights,
  `δ(B) ≤ δ(A) + c(B)` for `B ⊆ A`, so `δ(B) ≤ 𝒲 + c(B)`.
* `exists_card_eq_cutIn_le_impedance`, `minBisection_le_impedance`: for nonnegative weights,
  `B ⊆ A` and every `m ≤ |B|`, some part `S ⊆ B` with `m` nodes has `cutIn w B S ≤ δ(A)`, so the
  minimum bisection of `B` is at most `δ(A)`.
* `width_crusadeOf_order_le`, `impedance_le_width_order_le`: the width bound for split trees.
* `three_pow_depth_le`, `depth_le_logb`: the depth of a `1/3`-balanced split tree.
* `width_order_le_logb`, `width_order_le_log_sq`: the polylogarithmic approximation.

## Implementation notes

The approximation guarantee of the balanced-cut step (Lemma 1 of the source, from Leighton and
Rao) and running times are not formalized: the guarantee is the hypothesis on the splits. The
minimum bisection takes parts of `⌊|B| / 2⌋` nodes, since a `1/2`-balanced cut of a bag with an
odd number of nodes does not exist; the source's bound `OPT_{G[B]}(1/2) ≤ δ(A)` is proved for
parts of every size (derived). The source states its bound as `O(log² k) δ(A)`; here the constant
is explicit.

## References

* Y. Yi, L. Shan, S. Wang, P. E. Paré and K. H. Johansson, *Dynamic Curing and Network Design in
  SIS Epidemic Processes*, arXiv:2211.06028, Section 2.1 (Definitions 1, 3, 4 and 5) and
  Section 4.1 (Algorithm 1, Theorem 2 and its proof).
* K. Drakopoulos, A. Ozdaglar and J. N. Tsitsiklis, *An efficient curing policy for epidemics on
  graphs*, IEEE Transactions on Network Science and Engineering 1 (2) (2014) 67–75, Lemma 1.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.Impedance

open Finset

variable {V K : Type*} [DecidableEq V] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Cuts

variable [Fintype V]

/-- The **cut** `c(A) = ∑_{u ∈ A} ∑_{v ∉ A} w u v` of a bag `A` of nodes: the total weight
`w u v` from the nodes `u` of `A` to the nodes `v` outside `A`. -/
def cut (w : V → V → K) (A : Finset V) : K :=
  ∑ u ∈ A, ∑ v ∈ Aᶜ, w u v

/-- The **width** of a sequence of bags `p = [p₀, …, pₖ]`: the largest of the cuts `c(pᵢ)` and
`0`, that is `max (c p₀) (max (c p₁) … (max (c pₖ) 0))`. -/
def width (w : V → V → K) (p : List (Finset V)) : K :=
  p.foldr (fun s m => max (cut w s) m) 0

end Cuts

/-- The cut of a part `S` inside a bag `B`: the total weight `∑_{u ∈ S} ∑_{v ∈ B \ S} w u v`
from the nodes of `S` to the other nodes of `B` (the cut of `S` in the subgraph `G[B]`). -/
def cutIn (w : V → V → K) (B S : Finset V) : K :=
  ∑ u ∈ S, ∑ v ∈ B \ S, w u v

/-- A **crusade** from the bag `A` to the bag `B`: a sequence of bags `p = [p₀, …, pₖ]` with
`p₀ = A` and `pₖ = B` in which each bag `pᵢ₊₁` is contained in `pᵢ` and `pᵢ \ pᵢ₊₁` has exactly
one node. -/
def IsCrusade (A B : Finset V) (p : List (Finset V)) : Prop :=
  p.head? = some A ∧ p.getLast? = some B ∧
    p.IsChain fun s t => t ⊆ s ∧ (s \ t).card = 1

/-- The sequence of bags that removes the nodes of the list `l` one at a time in the order of
`l`: the bags of the nodes of the tails `l, l.tail, …, []`. -/
def crusadeOf (l : List V) : List (Finset V) :=
  l.tails.map List.toFinset

/-- The **orderings** of the bag `A`: the permutations (`List.permutations'`) of a list of the
nodes of `A`. -/
def orderings (A : Finset V) : Finset (List V) :=
  (Quot.liftOn A.val (fun l => (l.permutations' : Multiset (List V)))
    fun _ _ h => Multiset.coe_eq_coe.2 (List.Perm.permutations' h)).toFinset

theorem mem_orderings {A : Finset V} {l : List V} :
    l ∈ orderings A ↔ l.Nodup ∧ l.toFinset = A := by
  obtain ⟨t, ht⟩ := Quot.exists_rep A.val
  have hA : A.val = (t : Multiset V) := ht.symm
  have key : l ∈ orderings A ↔ (l : Multiset V) = A.val := by
    rw [orderings, Multiset.mem_toFinset, hA]
    change l ∈ (t.permutations' : Multiset (List V)) ↔ _
    rw [Multiset.mem_coe, List.mem_permutations', Multiset.coe_eq_coe]
  rw [key]
  constructor
  · intro h
    have hn : l.Nodup := by
      rw [← Multiset.coe_nodup, h]
      exact A.nodup
    refine ⟨hn, ?_⟩
    ext x
    rw [List.mem_toFinset, ← Finset.mem_val, ← h, Multiset.mem_coe]
  · rintro ⟨hn, rfl⟩
    rw [List.toFinset_val, hn.dedup]

theorem orderings_nonempty (A : Finset V) : (orderings A).Nonempty := by
  obtain ⟨t, ht⟩ := Quot.exists_rep A.val
  refine ⟨t, ?_⟩
  rw [orderings, Multiset.mem_toFinset, ← ht]
  change t ∈ (t.permutations' : Multiset (List V))
  rw [Multiset.mem_coe, List.mem_permutations']

section Impedance

variable [Fintype V]

/-- The **impedance** `δ(A)` of the bag `A`: the least width of the sequence `crusadeOf l` over
the orderings `l` of `A`. -/
def impedance (w : V → V → K) (A : Finset V) : K :=
  (orderings A).inf' (orderings_nonempty A) fun l => width w (crusadeOf l)

/-- The **cutwidth** `𝒲 = δ(V)` of the weighted graph: the impedance of the bag of all nodes. -/
def cutwidth (w : V → V → K) : K :=
  impedance w univ

end Impedance

/-- The **minimum bisection** of the bag `B`: the least cut `cutIn w B S` inside `B` over the
parts `S ⊆ B` with `⌊|B| / 2⌋` nodes. -/
def minBisection (w : V → V → K) (B : Finset V) : K :=
  (B.powersetCard (B.card / 2)).inf' (powersetCard_nonempty.2 (Nat.div_le_self _ _))
    (cutIn w B)

/-! ### Crusades and orderings -/

theorem crusadeOf_cons (a : V) (l : List V) :
    crusadeOf (a :: l) = (a :: l).toFinset :: crusadeOf l := by
  simp [crusadeOf]

@[simp] theorem crusadeOf_nil : crusadeOf ([] : List V) = [∅] := by
  simp [crusadeOf]

theorem length_crusadeOf (l : List V) : (crusadeOf l).length = l.length + 1 := by
  simp [crusadeOf]

theorem head?_crusadeOf (l : List V) : (crusadeOf l).head? = some l.toFinset := by
  cases l <;> simp [crusadeOf]

theorem getLast?_crusadeOf (l : List V) : (crusadeOf l).getLast? = some ∅ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [crusadeOf_cons, List.getLast?_cons, ih]
    rfl

theorem toFinset_mem_crusadeOf (l : List V) : l.toFinset ∈ crusadeOf l := by
  cases l <;> simp [crusadeOf]

theorem subset_of_mem_crusadeOf {l : List V} {S : Finset V} (hS : S ∈ crusadeOf l) :
    S ⊆ l.toFinset := by
  simp only [crusadeOf, List.mem_map, List.mem_tails] at hS
  obtain ⟨t, ht, rfl⟩ := hS
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  exact ht.subset hx

/-- Removing the nodes of a list `l` with no repeated entry one at a time gives a crusade from
the bag `l.toFinset` of its nodes to `∅`. -/
theorem isCrusade_crusadeOf {l : List V} (hl : l.Nodup) :
    IsCrusade l.toFinset ∅ (crusadeOf l) := by
  refine ⟨head?_crusadeOf l, getLast?_crusadeOf l, ?_⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [crusadeOf_cons]
    cases l with
    | nil => simp
    | cons b l =>
      rw [crusadeOf_cons] at ih ⊢
      refine List.IsChain.cons_cons ⟨?_, ?_⟩ (ih hl.2)
      · intro x hx
        simp only [List.mem_toFinset, List.mem_cons] at hx ⊢
        exact Or.inr hx
      · have : (a :: b :: l).toFinset \ (b :: l).toFinset = {a} := by
          ext x
          simp only [mem_sdiff, List.mem_toFinset, List.mem_cons, mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact h1
            · exact absurd h1 h2
          · rintro rfl
            exact ⟨Or.inl rfl, fun h => hl.1 (List.mem_cons.2 h)⟩
        rw [this, card_singleton]

/-- **Crusades are orderings.** A sequence of bags `p` is a crusade from `A` to `∅` exactly when
it removes the nodes of some ordering `l` of `A` one at a time: `l` has no repeated entry, its
nodes are those of `A`, and `p = crusadeOf l`. -/
theorem isCrusade_iff {A : Finset V} {p : List (Finset V)} :
    IsCrusade A ∅ p ↔ ∃ l, l.Nodup ∧ l.toFinset = A ∧ p = crusadeOf l := by
  constructor
  · intro hp
    induction p generalizing A with
    | nil => simp [IsCrusade] at hp
    | cons s q ih =>
      obtain ⟨hh, hlast, hc⟩ := hp
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases q with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact ⟨[], List.nodup_nil, by simp, by simp⟩
      | cons t q =>
        rw [List.isChain_cons_cons] at hc
        obtain ⟨⟨hts, hcard⟩, hc⟩ := hc
        have hq : IsCrusade t ∅ (t :: q) := ⟨rfl, by simpa using hlast, hc⟩
        obtain ⟨l, hl, hlt, hql⟩ := ih hq
        obtain ⟨a, ha⟩ := card_eq_one.1 hcard
        have haA : a ∈ s := (mem_sdiff.1 (ha ▸ mem_singleton_self a)).1
        have hat : a ∉ t := (mem_sdiff.1 (ha ▸ mem_singleton_self a)).2
        have hs : s = insert a t := by
          ext x
          constructor
          · intro hx
            by_cases hxt : x ∈ t
            · exact mem_insert_of_mem hxt
            · have : x ∈ s \ t := mem_sdiff.2 ⟨hx, hxt⟩
              rw [ha, mem_singleton] at this
              exact this ▸ mem_insert_self a t
          · intro hx
            rcases mem_insert.1 hx with rfl | hx
            · exact haA
            · exact hts hx
        refine ⟨a :: l, List.nodup_cons.2 ⟨?_, hl⟩, ?_, ?_⟩
        · rw [← List.mem_toFinset, hlt]
          exact hat
        · rw [List.toFinset_cons, hlt, hs]
        · rw [hql, crusadeOf_cons, List.toFinset_cons, hlt, hs]
  · rintro ⟨l, hl, rfl, rfl⟩
    exact isCrusade_crusadeOf hl

/-! ### Width -/

section Width

variable [Fintype V]

omit [IsStrictOrderedRing K] in
theorem width_nonneg (w : V → V → K) (p : List (Finset V)) : 0 ≤ width w p := by
  induction p with
  | nil => simp [width]
  | cons s p ih => exact le_max_of_le_right ih

omit [IsStrictOrderedRing K] in
theorem cut_le_width (w : V → V → K) {p : List (Finset V)} {S : Finset V} (hS : S ∈ p) :
    cut w S ≤ width w p := by
  induction p with
  | nil => simp at hS
  | cons s p ih =>
    rcases List.mem_cons.1 hS with rfl | hS
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hS)

omit [IsStrictOrderedRing K] in
theorem width_le {w : V → V → K} {p : List (Finset V)} {x : K} (hx : 0 ≤ x)
    (h : ∀ S ∈ p, cut w S ≤ x) : width w p ≤ x := by
  induction p with
  | nil => simpa [width] using hx
  | cons s p ih =>
    exact max_le (h s List.mem_cons_self) (ih fun S hS => h S (List.mem_cons_of_mem s hS))

end Width

/-! ### Impedance -/

section ImpedanceFacts

variable [Fintype V]

omit [IsStrictOrderedRing K] in
/-- **The impedance is at most the width of every crusade.** For every crusade `p` from `A` to
`∅`, `δ(A) ≤ z(p)`. -/
theorem impedance_le_width (w : V → V → K) {A : Finset V} {p : List (Finset V)}
    (hp : IsCrusade A ∅ p) : impedance w A ≤ width w p := by
  obtain ⟨l, hl, hlA, rfl⟩ := isCrusade_iff.1 hp
  exact inf'_le _ (mem_orderings.2 ⟨hl, hlA⟩)

omit [IsStrictOrderedRing K] in
/-- **An optimal crusade exists.** Some crusade `p` from `A` to `∅` has width `z(p) = δ(A)`. -/
theorem exists_isCrusade_width_eq_impedance (w : V → V → K) (A : Finset V) :
    ∃ p, IsCrusade A ∅ p ∧ width w p = impedance w A := by
  obtain ⟨l, hl, he⟩ := exists_mem_eq_inf' (orderings_nonempty A)
    (fun l => width w (crusadeOf l))
  obtain ⟨hn, hlA⟩ := mem_orderings.1 hl
  exact ⟨crusadeOf l, hlA ▸ isCrusade_crusadeOf hn, he.symm⟩

omit [IsStrictOrderedRing K] in
theorem impedance_nonneg (w : V → V → K) (A : Finset V) : 0 ≤ impedance w A :=
  le_inf' _ _ fun _ _ => width_nonneg w _

omit [IsStrictOrderedRing K] in
/-- **The cut is at most the impedance:** `c(A) ≤ δ(A)`. -/
theorem cut_le_impedance (w : V → V → K) (A : Finset V) : cut w A ≤ impedance w A := by
  refine le_inf' _ _ fun l hl => ?_
  obtain ⟨-, hlA⟩ := mem_orderings.1 hl
  exact hlA ▸ cut_le_width w (toFinset_mem_crusadeOf l)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem cut_empty (w : V → V → K) : cut w ∅ = 0 := by
  simp [cut]

omit [IsStrictOrderedRing K] in
/-- The empty bag has impedance `0`. -/
@[simp] theorem impedance_empty (w : V → V → K) : impedance w ∅ = 0 := by
  refine le_antisymm ?_ (impedance_nonneg w ∅)
  have h := impedance_le_width w (A := ∅) (isCrusade_crusadeOf (l := ([] : List V)) List.nodup_nil)
  simpa [width] using h

theorem cut_nonneg {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) (A : Finset V) : 0 ≤ cut w A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _ _

end ImpedanceFacts

theorem cutIn_nonneg {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) (B S : Finset V) :
    0 ≤ cutIn w B S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _ _

/-! ### Restricting a crusade to a smaller bag -/

private theorem sum_union_le {f : V → K} (hf : ∀ v, 0 ≤ f v) (s t : Finset V) :
    ∑ v ∈ s ∪ t, f v ≤ ∑ v ∈ s, f v + ∑ v ∈ t, f v := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)

omit [DecidableEq V] in
private theorem sum_sum_mono {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) {S S' X X' : Finset V}
    (hS : S ⊆ S') (hX : X ⊆ X') :
    ∑ u ∈ S, ∑ v ∈ X, w u v ≤ ∑ u ∈ S', ∑ v ∈ X', w u v := by
  calc ∑ u ∈ S, ∑ v ∈ X, w u v ≤ ∑ u ∈ S, ∑ v ∈ X', w u v :=
        sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => hw _ _
    _ ≤ ∑ u ∈ S', ∑ v ∈ X', w u v :=
        sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sum_nonneg fun _ _ => hw _ _

omit [DecidableEq V] in
private theorem exists_tails_filter (P : V → Prop) [DecidablePred P] (l : List V) :
    ∀ t' ∈ (l.filter P).tails, ∃ t ∈ l.tails, t' = t.filter P := by
  induction l with
  | nil => intro t' ht'; exact ⟨[], by simp, by simpa using ht'⟩
  | cons a l ih =>
    intro t' ht'
    by_cases ha : P a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.tails_cons, List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact ⟨a :: l, by simp, by rw [List.filter_cons_of_pos (by simpa using ha)]⟩
      · obtain ⟨t, ht, rfl⟩ := ih t' ht'
        exact ⟨t, by rw [List.tails_cons]; exact List.mem_cons_of_mem _ ht, rfl⟩
    · rw [List.filter_cons_of_neg (by simpa using ha)] at ht'
      obtain ⟨t, ht, rfl⟩ := ih t' ht'
      exact ⟨t, by rw [List.tails_cons]; exact List.mem_cons_of_mem _ ht, rfl⟩

/-- **Restricting an ordering.** For a list `l` and a bag `B`, every bag of
`crusadeOf (l.filter (· ∈ B))` is `T ∩ B` for a bag `T` of `crusadeOf l`. -/
theorem exists_mem_crusadeOf_eq_inter (B : Finset V) {l : List V} {S : Finset V}
    (hS : S ∈ crusadeOf (l.filter (· ∈ B))) : ∃ T ∈ crusadeOf l, S = T ∩ B := by
  simp only [crusadeOf, List.mem_map] at hS ⊢
  obtain ⟨t', ht', rfl⟩ := hS
  obtain ⟨t, ht, rfl⟩ := exists_tails_filter (· ∈ B) l t' ht'
  refine ⟨t.toFinset, ⟨t, ht, rfl⟩, ?_⟩
  ext x
  simp

section Restrict

variable [Fintype V]

/-- For nonnegative weights `w` and bags `T` and `B`, `c(T ∩ B) ≤ c(T) + c(B)`. -/
theorem cut_inter_le {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) (T B : Finset V) :
    cut w (T ∩ B) ≤ cut w T + cut w B := by
  unfold cut
  calc ∑ u ∈ T ∩ B, ∑ v ∈ (T ∩ B)ᶜ, w u v
      ≤ ∑ u ∈ T ∩ B, (∑ v ∈ Tᶜ, w u v + ∑ v ∈ Bᶜ, w u v) := by
        refine sum_le_sum fun u _ => ?_
        rw [compl_inter]
        exact sum_union_le (fun _ => hw _ _) _ _
    _ = ∑ u ∈ T ∩ B, ∑ v ∈ Tᶜ, w u v + ∑ u ∈ T ∩ B, ∑ v ∈ Bᶜ, w u v := sum_add_distrib
    _ ≤ _ := add_le_add (sum_sum_mono hw inter_subset_left subset_rfl)
        (sum_sum_mono hw inter_subset_right subset_rfl)

/-- **Impedance of a sub-bag** (Lemma 1 of Drakopoulos, Ozdaglar and Tsitsiklis with the bag of
all nodes replaced by any bag `A ⊇ B`, derived). For nonnegative weights `w` and bags `B ⊆ A`,
`δ(B) ≤ δ(A) + c(B)`. -/
theorem impedance_le_impedance_add_cut {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v)
    {A B : Finset V} (hBA : B ⊆ A) : impedance w B ≤ impedance w A + cut w B := by
  obtain ⟨l, hl, he⟩ := exists_mem_eq_inf' (orderings_nonempty A)
    (fun l => width w (crusadeOf l))
  obtain ⟨hn, hlA⟩ := mem_orderings.1 hl
  have hB : (l.filter (· ∈ B)).toFinset = B := by
    ext x
    simp only [List.toFinset_filter, mem_filter, List.mem_toFinset, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hx
      exact ⟨by rw [← List.mem_toFinset, hlA]; exact hBA hx, hx⟩
  have hcr := hB ▸ isCrusade_crusadeOf (hn.filter (· ∈ B))
  refine (impedance_le_width w hcr).trans (width_le ?_ fun S hS => ?_)
  · exact add_nonneg (impedance_nonneg w A) (cut_nonneg hw B)
  · obtain ⟨T, hT, rfl⟩ := exists_mem_crusadeOf_eq_inter B hS
    refine (cut_inter_le hw T B).trans (add_le_add ?_ le_rfl)
    rw [impedance, he]
    exact cut_le_width w hT

/-- **Impedance and cutwidth** (Drakopoulos, Ozdaglar and Tsitsiklis, Lemma 1, as used in the
proof of Lemma 2 of Yi, Shan, Wang, Paré and Johansson). For nonnegative weights `w`, every bag
`B` has `δ(B) ≤ 𝒲 + c(B)`. -/
theorem impedance_le_cutwidth_add_cut {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v)
    (B : Finset V) : impedance w B ≤ cutwidth w + cut w B :=
  impedance_le_impedance_add_cut hw (subset_univ B)

/-- **Balanced parts are cheap.** For nonnegative weights `w`, bags `B ⊆ A` and every
`m ≤ |B|`, some part `S ⊆ B` with `m` nodes has `cutIn w B S ≤ δ(A)`. -/
theorem exists_card_eq_cutIn_le_impedance {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v)
    {A B : Finset V} (hBA : B ⊆ A) {m : ℕ} (hm : m ≤ B.card) :
    ∃ S ⊆ B, S.card = m ∧ cutIn w B S ≤ impedance w A := by
  obtain ⟨l, hl, he⟩ := exists_mem_eq_inf' (orderings_nonempty A)
    (fun l => width w (crusadeOf l))
  obtain ⟨hn, hlA⟩ := mem_orderings.1 hl
  set l' := l.filter (· ∈ B) with hl'
  have hn' : l'.Nodup := hn.filter _
  have hB : l'.toFinset = B := by
    ext x
    simp only [hl', List.toFinset_filter, mem_filter, List.mem_toFinset, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hx
      exact ⟨by rw [← List.mem_toFinset, hlA]; exact hBA hx, hx⟩
  have hlen : l'.length = B.card := by
    rw [← hB, List.toFinset_card_of_nodup hn']
  set t' := l'.drop (l'.length - m) with ht'
  have ht'mem : t'.toFinset ∈ crusadeOf l' := by
    simp only [crusadeOf, List.mem_map, List.mem_tails]
    exact ⟨t', List.drop_suffix _ _, rfl⟩
  obtain ⟨T, hT, hST⟩ := exists_mem_crusadeOf_eq_inter B ht'mem
  refine ⟨t'.toFinset, hB ▸ subset_of_mem_crusadeOf ht'mem, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (hn'.sublist (List.drop_sublist _ _)), List.length_drop]
    omega
  · rw [hST]
    calc cutIn w B (T ∩ B) ≤ ∑ u ∈ T, ∑ v ∈ Tᶜ, w u v := by
          refine sum_sum_mono hw inter_subset_left fun x hx => ?_
          simp only [mem_sdiff, mem_inter, not_and] at hx
          exact mem_compl.2 fun hxT => hx.2 hxT hx.1
      _ ≤ impedance w A := by
          rw [impedance, he]
          exact cut_le_width w hT

/-- **The minimum bisection is at most the impedance.** For nonnegative weights `w` and bags
`B ⊆ A`, the minimum bisection of `B` is at most `δ(A)`. -/
theorem minBisection_le_impedance {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v)
    {A B : Finset V} (hBA : B ⊆ A) : minBisection w B ≤ impedance w A := by
  obtain ⟨S, hSB, hS, hle⟩ :=
    exists_card_eq_cutIn_le_impedance hw hBA (Nat.div_le_self B.card 2)
  exact (inf'_le _ (mem_powersetCard.2 ⟨hSB, hS⟩)).trans hle

end Restrict

/-! ### Recursive balanced cuts -/

/-- A **split tree** on the nodes `V`: a leaf holding one node, or a node splitting its bag into
the bag of a left subtree and the bag of a right subtree (the recursion tree of a recursive
balanced-cut algorithm). -/
inductive SplitTree (V : Type*) where
  /-- A leaf holding one node. -/
  | leaf : V → SplitTree V
  /-- A split into a left subtree and a right subtree. -/
  | node : SplitTree V → SplitTree V → SplitTree V

namespace SplitTree

/-- The bag of a split tree: the nodes at its leaves. -/
def support : SplitTree V → Finset V
  | leaf v => {v}
  | node l r => l.support ∪ r.support

/-- The leaf order of a split tree: the nodes of the left subtree, then those of the right
subtree. -/
def order : SplitTree V → List V
  | leaf v => [v]
  | node l r => l.order ++ r.order

/-- The depth of a split tree: `0` for a leaf, and one more than the larger depth of the two
subtrees for a split. -/
def depth : SplitTree V → ℕ
  | leaf _ => 0
  | node l r => max l.depth r.depth + 1

/-- A split tree whose splits are disjoint: at every split the bags of the two subtrees are
disjoint. -/
def IsDisjoint : SplitTree V → Prop
  | leaf _ => True
  | node l r => l.IsDisjoint ∧ r.IsDisjoint ∧ Disjoint l.support r.support

/-- Every split of the tree satisfies `P B L R`, where `B` is the bag of the split and `L`, `R`
are the bags of its left and right subtrees. -/
def AllSplits (P : Finset V → Finset V → Finset V → Prop) : SplitTree V → Prop
  | leaf _ => True
  | node l r => P (l.support ∪ r.support) l.support r.support ∧ l.AllSplits P ∧ r.AllSplits P

theorem support_nonempty (T : SplitTree V) : T.support.Nonempty := by
  induction T with
  | leaf v => exact singleton_nonempty v
  | node l r ihl _ => exact ihl.mono subset_union_left

theorem toFinset_order (T : SplitTree V) : T.order.toFinset = T.support := by
  induction T with
  | leaf v => simp [order, support]
  | node l r ihl ihr => simp [order, support, List.toFinset_append, ihl, ihr]

theorem nodup_order {T : SplitTree V} (hT : T.IsDisjoint) : T.order.Nodup := by
  induction T with
  | leaf v => simp [order]
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := hT
    refine List.nodup_append.2 ⟨ihl hl, ihr hr, fun a ha b hb hab => ?_⟩
    rw [← List.mem_toFinset, toFinset_order] at ha hb
    exact disjoint_left.1 hd ha (hab ▸ hb)

theorem AllSplits.mono {P Q : Finset V → Finset V → Finset V → Prop} {T : SplitTree V}
    (h : ∀ B L R, B ⊆ T.support → P B L R → Q B L R) (hT : T.AllSplits P) :
    T.AllSplits Q := by
  induction T with
  | leaf v => trivial
  | node l r ihl ihr =>
    obtain ⟨h0, hl, hr⟩ := hT
    refine ⟨h _ _ _ subset_rfl h0, ihl (fun B L R hB => h B L R ?_) hl,
      ihr (fun B L R hB => h B L R ?_) hr⟩
    · exact hB.trans subset_union_left
    · exact hB.trans subset_union_right

/-- For a split tree `T` with disjoint splits, removing the nodes in the leaf order `T.order`
gives a crusade from the bag `T.support` to `∅`. -/
theorem isCrusade_crusadeOf_order {T : SplitTree V} (hT : T.IsDisjoint) :
    IsCrusade T.support ∅ (crusadeOf T.order) :=
  toFinset_order T ▸ isCrusade_crusadeOf (nodup_order hT)

end SplitTree

open SplitTree

private theorem mem_crusadeOf_append {l₁ l₂ : List V} {S : Finset V}
    (hS : S ∈ crusadeOf (l₁ ++ l₂)) :
    (∃ S' ∈ crusadeOf l₁, S = S' ∪ l₂.toFinset) ∨ S ∈ crusadeOf l₂ := by
  induction l₁ with
  | nil => exact Or.inr hS
  | cons a l₁ ih =>
    rw [List.cons_append, crusadeOf_cons, List.mem_cons] at hS
    rcases hS with rfl | hS
    · exact Or.inl ⟨(a :: l₁).toFinset, toFinset_mem_crusadeOf _, by
        rw [← List.cons_append, List.toFinset_append]⟩
    · rcases ih hS with ⟨S', hS', rfl⟩ | h
      · exact Or.inl ⟨S', by rw [crusadeOf_cons]; exact List.mem_cons_of_mem _ hS', rfl⟩
      · exact Or.inr h

/-- **Cuts inside the bag of a split tree.** Let `w` be nonnegative and let `T` be a split tree
with disjoint splits in which every split of a bag `B` into `L` and `R` has
`cutIn w B R ≤ M`, with `0 ≤ M`. Then every bag `S` of the crusade `crusadeOf T.order` has
`cutIn w T.support S ≤ T.depth * M`. -/
theorem cutIn_le_depth_mul {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) {M : K} (hM : 0 ≤ M)
    {T : SplitTree V} (hT : T.IsDisjoint) (hcut : T.AllSplits fun B _ R => cutIn w B R ≤ M)
    {S : Finset V} (hS : S ∈ crusadeOf T.order) : cutIn w T.support S ≤ T.depth * M := by
  induction T generalizing S with
  | leaf v =>
    simp only [order, crusadeOf_cons, crusadeOf_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hS
    rcases hS with rfl | rfl <;> simp [cutIn, support, depth]
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := hT
    obtain ⟨h0, hcl, hcr⟩ := hcut
    simp only [support, depth, order] at hS h0 ⊢
    have hdepth : (l.depth : K) * M + M ≤ ((max l.depth r.depth + 1 : ℕ) : K) * M ∧
        M + (r.depth : K) * M ≤ ((max l.depth r.depth + 1 : ℕ) : K) * M := by
      push_cast
      constructor
      · nlinarith [show (l.depth : K) ≤ max (l.depth : K) (r.depth : K) from le_max_left _ _]
      · nlinarith [show (r.depth : K) ≤ max (l.depth : K) (r.depth : K) from le_max_right _ _]
    have hRL : ∑ u ∈ r.support, ∑ v ∈ l.support, w u v ≤ M := by
      refine le_trans ?_ h0
      refine sum_sum_mono hw subset_rfl fun x hx => mem_sdiff.2 ⟨mem_union_left _ hx, ?_⟩
      exact disjoint_left.1 hd hx
    rcases mem_crusadeOf_append hS with ⟨S', hS', rfl⟩ | hS
    · rw [toFinset_order] at *
      have hS'l : S' ⊆ l.support := toFinset_order l ▸ subset_of_mem_crusadeOf hS'
      have hdisj : Disjoint S' r.support := disjoint_of_subset_left hS'l hd
      have hsub : (l.support ∪ r.support) \ (S' ∪ r.support) ⊆ l.support \ S' := by
        intro x hx
        simp only [mem_sdiff, mem_union, not_or] at hx ⊢
        rcases hx.1 with h | h
        · exact ⟨h, hx.2.1⟩
        · exact absurd h hx.2.2
      calc cutIn w (l.support ∪ r.support) (S' ∪ r.support)
          = ∑ u ∈ S', ∑ v ∈ (l.support ∪ r.support) \ (S' ∪ r.support), w u v +
            ∑ u ∈ r.support, ∑ v ∈ (l.support ∪ r.support) \ (S' ∪ r.support), w u v :=
            sum_union hdisj
        _ ≤ cutIn w l.support S' + ∑ u ∈ r.support, ∑ v ∈ l.support, w u v :=
            add_le_add (sum_sum_mono hw subset_rfl hsub)
              (sum_sum_mono hw subset_rfl (hsub.trans sdiff_subset))
        _ ≤ l.depth * M + M := add_le_add (ihl hl hcl hS') hRL
        _ ≤ _ := hdepth.1
    · have hSr : S ⊆ r.support := toFinset_order r ▸ subset_of_mem_crusadeOf hS
      have hsub : (l.support ∪ r.support) \ S ⊆ l.support ∪ r.support \ S := by
        intro x hx
        simp only [mem_sdiff, mem_union] at hx ⊢
        tauto
      calc cutIn w (l.support ∪ r.support) S
          ≤ ∑ u ∈ S, ∑ v ∈ l.support ∪ r.support \ S, w u v :=
            sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw _ _
        _ ≤ ∑ u ∈ S, (∑ v ∈ l.support, w u v + ∑ v ∈ r.support \ S, w u v) :=
            sum_le_sum fun u _ => sum_union_le (fun _ => hw _ _) _ _
        _ = ∑ u ∈ S, ∑ v ∈ l.support, w u v + cutIn w r.support S := sum_add_distrib
        _ ≤ M + r.depth * M :=
            add_le_add ((sum_sum_mono hw hSr subset_rfl).trans hRL) (ihr hr hcr hS)
        _ ≤ _ := hdepth.2

section Approximation

variable [Fintype V]

theorem cut_le_cut_add_cutIn {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) {A S : Finset V}
    (hSA : S ⊆ A) : cut w S ≤ cut w A + cutIn w A S := by
  unfold cut cutIn
  have hsub : Sᶜ ⊆ Aᶜ ∪ A \ S := by
    intro x hx
    rw [mem_compl] at hx
    by_cases hxA : x ∈ A
    · exact mem_union_right _ (mem_sdiff.2 ⟨hxA, hx⟩)
    · exact mem_union_left _ (mem_compl.2 hxA)
  calc ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v ≤ ∑ u ∈ S, (∑ v ∈ Aᶜ, w u v + ∑ v ∈ A \ S, w u v) :=
        sum_le_sum fun u _ => (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw _ _).trans
          (sum_union_le (fun _ => hw _ _) _ _)
    _ = ∑ u ∈ S, ∑ v ∈ Aᶜ, w u v + ∑ u ∈ S, ∑ v ∈ A \ S, w u v := sum_add_distrib
    _ ≤ _ := add_le_add (sum_sum_mono hw hSA subset_rfl) le_rfl

/-- **Width of a split-tree crusade.** Let `w` be nonnegative and let `T` be a split tree with
disjoint splits in which every split of a bag `B` into `L` and `R` has `cutIn w B R ≤ M`, with
`0 ≤ M`. Then the crusade `crusadeOf T.order` from the bag `A` of `T` to `∅` has width at most
`c(A) + T.depth * M`. -/
theorem width_crusadeOf_order_le {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) {M : K} (hM : 0 ≤ M)
    {T : SplitTree V} (hT : T.IsDisjoint) (hcut : T.AllSplits fun B _ R => cutIn w B R ≤ M) :
    width w (crusadeOf T.order) ≤ cut w T.support + T.depth * M := by
  refine width_le (add_nonneg (cut_nonneg hw _) (by positivity)) fun S hS => ?_
  have hSA : S ⊆ T.support := toFinset_order T ▸ subset_of_mem_crusadeOf hS
  exact (cut_le_cut_add_cutIn hw hSA).trans
    (add_le_add le_rfl (cutIn_le_depth_mul hw hM hT hcut hS))

/-- **Recursive balanced cuts approximate the impedance** (Yi, Shan, Wang, Paré and Johansson,
Theorem 2, relative to the guarantee of the balanced-cut step). Let `w` be nonnegative, let
`0 ≤ β`, and let `T` be a split tree with disjoint splits and bag `A` in which every split of a
bag `B` into `L` and `R` has `cutIn w B R ≤ β * minBisection w B`. Then the crusade
`crusadeOf T.order` from `A` to `∅` has width `z` with
`δ(A) ≤ z ≤ (1 + T.depth * β) * δ(A)`. -/
theorem impedance_le_width_order_le {w : V → V → K} (hw : ∀ u v, 0 ≤ w u v) {β : K}
    (hβ : 0 ≤ β) {T : SplitTree V} (hT : T.IsDisjoint)
    (hcut : T.AllSplits fun B _ R => cutIn w B R ≤ β * minBisection w B) :
    impedance w T.support ≤ width w (crusadeOf T.order) ∧
      width w (crusadeOf T.order) ≤ (1 + T.depth * β) * impedance w T.support := by
  refine ⟨impedance_le_width w (isCrusade_crusadeOf_order hT), ?_⟩
  have hδ := impedance_nonneg w T.support
  have hcut' : T.AllSplits fun B _ R => cutIn w B R ≤ β * impedance w T.support :=
    AllSplits.mono (fun B _ _ hB h => h.trans
      (mul_le_mul_of_nonneg_left (minBisection_le_impedance hw hB) hβ)) hcut
  calc width w (crusadeOf T.order)
      ≤ cut w T.support + T.depth * (β * impedance w T.support) :=
        width_crusadeOf_order_le hw (mul_nonneg hβ hδ) hT hcut'
    _ ≤ impedance w T.support + T.depth * (β * impedance w T.support) :=
        add_le_add (cut_le_impedance w _) le_rfl
    _ = (1 + T.depth * β) * impedance w T.support := by ring

end Approximation

/-- **Depth of a balanced split tree.** If every split of a bag `B` of the split tree `T` (with
disjoint splits) into `L` and `R` is `1/3`-balanced, `|B| ≤ 3 |L|` and `|B| ≤ 3 |R|`, then
`3 ^ T.depth ≤ 2 ^ T.depth * |T.support|`. -/
theorem three_pow_depth_le {T : SplitTree V} (hT : T.IsDisjoint)
    (hb : T.AllSplits fun B L R => B.card ≤ 3 * L.card ∧ B.card ≤ 3 * R.card) :
    3 ^ T.depth ≤ 2 ^ T.depth * T.support.card := by
  induction T with
  | leaf v => simp [depth, support]
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := hT
    obtain ⟨⟨hbl, hbr⟩, hbl', hbr'⟩ := hb
    simp only [depth, support] at hbl hbr ⊢
    have hcard := card_union_eq_card_add_card.2 hd
    rw [hcard] at hbl hbr ⊢
    have h1 := ihl hl hbl'
    have h2 := ihr hr hbr'
    rcases le_total l.depth r.depth with h | h
    · rw [max_eq_right h, pow_succ, pow_succ]
      have h3 : 3 ^ r.depth * 3 ≤ 2 ^ r.depth * r.support.card * 3 := Nat.mul_le_mul_right 3 h2
      have h4 : 2 ^ r.depth * r.support.card * 3 ≤ 2 ^ r.depth * 2 * (l.support.card +
          r.support.card) := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact h3.trans h4
    · rw [max_eq_left h, pow_succ, pow_succ]
      have h3 : 3 ^ l.depth * 3 ≤ 2 ^ l.depth * l.support.card * 3 := Nat.mul_le_mul_right 3 h1
      have h4 : 2 ^ l.depth * l.support.card * 3 ≤ 2 ^ l.depth * 2 * (l.support.card +
          r.support.card) := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact h3.trans h4

/-- **Logarithmic depth.** If every split of the split tree `T` (with disjoint splits) is
`1/3`-balanced (`|B| ≤ 3 |L|` and `|B| ≤ 3 |R|`), then `T.depth ≤ log_{3/2} |T.support|`. -/
theorem depth_le_logb {T : SplitTree V} (hT : T.IsDisjoint)
    (hb : T.AllSplits fun B L R => B.card ≤ 3 * L.card ∧ B.card ≤ 3 * R.card) :
    (T.depth : ℝ) ≤ Real.logb (3 / 2) T.support.card := by
  have hk : (0 : ℝ) < T.support.card := by exact_mod_cast T.support_nonempty.card_pos
  rw [Real.le_logb_iff_rpow_le (by norm_num) hk, Real.rpow_natCast, div_pow]
  have h := three_pow_depth_le hT hb
  have h' : ((3 ^ T.depth : ℕ) : ℝ) ≤ ((2 ^ T.depth * T.support.card : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Polylogarithmic approximation of the impedance** (Yi, Shan, Wang, Paré and Johansson,
Theorem 2, relative to the guarantee of the balanced-cut step). Let `w : V → V → ℝ` be
nonnegative, let `0 ≤ β`, and let `T` be a split tree with disjoint `1/3`-balanced splits
(`|B| ≤ 3 |L|`, `|B| ≤ 3 |R|`) and bag `A` with `k` nodes in which every split of a bag `B` into
`L` and `R` has `cutIn w B R ≤ β * minBisection w B`. Then the crusade `crusadeOf T.order` from
`A` to `∅` has width `z` with `δ(A) ≤ z ≤ (1 + β * log_{3/2} k) * δ(A)`. -/
theorem width_order_le_logb [Fintype V] {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) {β : ℝ}
    (hβ : 0 ≤ β) {T : SplitTree V} (hT : T.IsDisjoint)
    (hb : T.AllSplits fun B L R => B.card ≤ 3 * L.card ∧ B.card ≤ 3 * R.card)
    (hcut : T.AllSplits fun B _ R => cutIn w B R ≤ β * minBisection w B) :
    impedance w T.support ≤ width w (crusadeOf T.order) ∧
      width w (crusadeOf T.order) ≤
        (1 + β * Real.logb (3 / 2) T.support.card) * impedance w T.support := by
  obtain ⟨h1, h2⟩ := impedance_le_width_order_le hw hβ hT hcut
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (impedance_nonneg w _))⟩
  have := depth_le_logb hT hb
  nlinarith

/-- **`O(log² k)` approximation of the impedance** (Yi, Shan, Wang, Paré and Johansson,
Theorem 2, for a balanced-cut step with an `a log k` guarantee). Let `w : V → V → ℝ` be
nonnegative, let `0 ≤ a`, and let `T` be a split tree with disjoint `1/3`-balanced splits
(`|B| ≤ 3 |L|`, `|B| ≤ 3 |R|`) and bag `A` with `k` nodes in which every split of a bag `B` into
`L` and `R` has `cutIn w B R ≤ a * log k * minBisection w B`. Then the crusade
`crusadeOf T.order` from `A` to `∅` has width `z` with
`δ(A) ≤ z ≤ (1 + a / log (3/2) * (log k) ^ 2) * δ(A)`. -/
theorem width_order_le_log_sq [Fintype V] {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) {a : ℝ}
    (ha : 0 ≤ a) {T : SplitTree V} (hT : T.IsDisjoint)
    (hb : T.AllSplits fun B L R => B.card ≤ 3 * L.card ∧ B.card ≤ 3 * R.card)
    (hcut : T.AllSplits fun B _ R =>
      cutIn w B R ≤ a * Real.log T.support.card * minBisection w B) :
    impedance w T.support ≤ width w (crusadeOf T.order) ∧
      width w (crusadeOf T.order) ≤
        (1 + a / Real.log (3 / 2) * Real.log T.support.card ^ 2) * impedance w T.support := by
  have hk : (1 : ℝ) ≤ T.support.card := by exact_mod_cast T.support_nonempty.card_pos
  have hlog : 0 ≤ Real.log T.support.card := Real.log_nonneg hk
  obtain ⟨h1, h2⟩ := width_order_le_logb hw (mul_nonneg ha hlog) hT hb hcut
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [Real.logb]
  ring

end MathlibExt.Combinatorics.Graph.Impedance
