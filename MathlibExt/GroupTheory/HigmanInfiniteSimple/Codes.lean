/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Generators
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Tree
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.PermLift
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Complete prefix codes and images of trees

A *complete prefix code* is a finite list of binary words such that every infinite binary sequence
begins with exactly one of them. The leaf addresses of a finite binary tree form such a code, and
conversely every complete prefix code lists the leaf addresses of a unique tree in some order. An
element of Thompson's group `V` that follows a prefix rule on the cone of every leaf of a tree `T`
maps the leaf addresses of `T` to another complete prefix code.

## Main definitions

* `ThompsonV.PrefixTree.addr T i`: the address of the `i`-th leaf of `T`.
* `ThompsonV.IsCode L`: `L` is a complete prefix code.
* `ThompsonV.Orders L R σ`: `L` lists the leaf addresses of `R` in the order given by `σ`.
* `ThompsonV.splitAt L i`: replace the `i`-th word of `L` by its two one-bit extensions.
* `ThompsonV.Fine g T`: `g` follows a prefix rule on the cone of every leaf of `T`.
* `ThompsonV.img g w`: the word that replaces the prefix `w` under `g`.

## Main results

* `ThompsonV.IsCode.exists_orders`, `ThompsonV.Orders.unique`: every complete prefix code lists
  the leaves of a unique tree in a unique order.
* `ThompsonV.Orders.split`: splitting a word of an ordered code corresponds to splitting a leaf.
* `ThompsonV.isCode_image`: the image of the leaves of a tree under a permutation that follows a
  prefix rule on each leaf is a complete prefix code.
* `ThompsonV.eq_of_rules`: two permutations that follow the same rules on the leaves of a tree are
  equal.
-/

@[expose] public section

namespace ThompsonV

open Cantor Gens

/-- Remove a leading bit `b` from a word, if the word begins with `b`. -/
private def strip (b : Bool) : List Bool → Option (List Bool)
  | [] => none
  | c :: w => if c = b then some w else none

private theorem strip_eq_some {b : Bool} {w x : List Bool} : strip b w = some x ↔ w = b :: x := by
  cases w with
  | nil => simp [strip]
  | cons c w => by_cases h : c = b <;> simp [strip, h]

private theorem filterMap_strip_map (b c : Bool) (l : List (List Bool)) :
    (l.map (c :: ·)).filterMap (strip b) = if c = b then l else [] := by
  induction l with
  | nil => simp
  | cons w l ih => by_cases h : c = b <;> simp_all [strip]

namespace PrefixTree

/-- The address of the `i`-th leaf of `T`, counted from the left. -/
def addr (T : PrefixTree) (i : Fin T.size) : List Bool :=
  T.leaves[(i : ℕ)]'(by rw [length_leaves]; exact i.2)

theorem getD_leaves (T : PrefixTree) (i : Fin T.size) : T.leaves.getD i [] = T.addr i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  rfl

theorem ofFn_addr (T : PrefixTree) : List.ofFn T.addr = T.leaves := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [addr]

theorem mem_leaves_iff {T : PrefixTree} {w : List Bool} : w ∈ T.leaves ↔ ∃ i, T.addr i = w := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, by simpa using hn⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, _, rfl⟩

theorem addr_mem (T : PrefixTree) (i : Fin T.size) : T.addr i ∈ T.leaves :=
  mem_leaves_iff.2 ⟨i, rfl⟩

/-- Every sequence begins with a leaf address of `T`. -/
theorem exists_mem_leaves (T : PrefixTree) (p : Cantor) : ∃ w ∈ T.leaves, ∃ q, p = pre w q := by
  induction T generalizing p with
  | leaf => exact ⟨[], by simp, p, rfl⟩
  | node l r ihl ihr =>
    cases hp : p 0 with
    | false =>
      obtain ⟨w, hw, q, hq⟩ := ihl (tail p)
      refine ⟨false :: w, by simp [hw], q, ?_⟩
      rw [pre_cons, ← hq, ← hp, cons_tail]
    | true =>
      obtain ⟨w, hw, q, hq⟩ := ihr (tail p)
      refine ⟨true :: w, by simp [hw], q, ?_⟩
      rw [pre_cons, ← hq, ← hp, cons_tail]

/-- Every sequence begins with the address of some leaf of `T`. -/
theorem cover (T : PrefixTree) (p : Cantor) : ∃ i : Fin T.size, ∃ q, p = pre (T.addr i) q := by
  obtain ⟨w, hw, q, rfl⟩ := T.exists_mem_leaves p
  obtain ⟨i, rfl⟩ := mem_leaves_iff.1 hw
  exact ⟨i, q, rfl⟩

/-- Different leaves have different addresses. -/
theorem addr_injective (T : PrefixTree) : Function.Injective T.addr := by
  intro i j h
  exact Fin.ext ((T.leaves_nodup.getElem_inj_iff).1 h)

/-- The addresses of two different leaves are incomparable. -/
theorem incomp_addr {T : PrefixTree} {i j : Fin T.size} (h : i ≠ j) :
    Incomp (T.addr i) (T.addr j) := by
  have hp := List.pairwise_iff_getElem.1 T.leaves_pairwise
  rcases lt_or_gt_of_ne h with h | h
  · exact hp _ _ _ _ h
  · exact Incomp.symm (hp _ _ _ _ h)

/-- A tree is determined by its leaf addresses, in any order. -/
theorem eq_of_perm {T U : PrefixTree} (h : T.leaves.Perm U.leaves) : T = U := by
  induction T generalizing U with
  | leaf =>
    cases U with
    | leaf => rfl
    | node c d =>
      have : [] ∈ (node c d).leaves := h.subset (by simp)
      simp at this
  | node a b iha ihb =>
    cases U with
    | leaf =>
      have : [] ∈ (node a b).leaves := h.symm.subset (by simp)
      simp at this
    | node c d =>
      have h0 := h.filterMap (strip false)
      have h1 := h.filterMap (strip true)
      simp only [leaves_node, List.filterMap_append, filterMap_strip_map] at h0 h1
      simp only [↓reduceIte, Bool.true_eq_false, List.append_nil, Bool.false_eq_true,
        List.nil_append] at h0 h1
      rw [iha h0, ihb h1]

end PrefixTree

/-! ### Complete prefix codes -/

/-- A *complete prefix code*: every sequence begins with a word of `L`, and no word of `L` is a
prefix of another one. -/
structure IsCode (L : List (List Bool)) : Prop where
  /-- Every sequence begins with a word of the list. -/
  cover : ∀ p : Cantor, ∃ w ∈ L, ∃ q, p = pre w q
  /-- No word of the list is a prefix of another one. -/
  pairwise : L.Pairwise Incomp

namespace IsCode

variable {L L' : List (List Bool)}

/-- The words of a complete prefix code are distinct. -/
theorem nodup (h : IsCode L) : L.Nodup :=
  h.pairwise.imp fun hab e => hab.1 (by subst e; exact List.prefix_refl _)

/-- A rearrangement of a complete prefix code is a complete prefix code. -/
theorem perm (h : IsCode L) (hL : L.Perm L') : IsCode L' where
  cover p := by
    obtain ⟨w, hw, q, hq⟩ := h.cover p
    exact ⟨w, hL.subset hw, q, hq⟩
  pairwise := (List.Perm.pairwise_iff Incomp.symm hL).1 h.pairwise

end IsCode

/-- The leaf addresses of a tree form a complete prefix code. -/
theorem PrefixTree.isCode (T : PrefixTree) : IsCode T.leaves :=
  ⟨T.exists_mem_leaves, T.leaves_pairwise⟩

private theorem eq_of_nil_mem {L : List (List Bool)} (hp : L.Pairwise Incomp) (h : [] ∈ L) :
    L = [[]] := by
  cases L with
  | nil => simp at h
  | cons a L =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 h with rfl | h
    · cases L with
      | nil => rfl
      | cons b L => exact absurd List.nil_prefix (hp.1 b (by simp)).1
    · exact absurd List.nil_prefix (hp.1 [] h).2

private theorem perm_split {L : List (List Bool)} (h : [] ∉ L) :
    L.Perm ((L.filterMap (strip false)).map (false :: ·) ++
      (L.filterMap (strip true)).map (true :: ·)) := by
  induction L with
  | nil => simp
  | cons w L ih =>
    have ih := ih fun h' => h (List.mem_cons_of_mem _ h')
    cases w with
    | nil => simp at h
    | cons c w =>
      cases c
      · simpa [strip] using ih
      · simp only [strip, List.filterMap_cons, Bool.true_eq_false, ↓reduceIte,
          List.map_cons]
        exact (ih.cons _).trans List.perm_middle.symm

private theorem IsCode.tails {L : List (List Bool)} (hL : IsCode L) (h0 : [] ∉ L) (b : Bool) :
    IsCode (L.filterMap (strip b)) where
  cover p := by
    obtain ⟨w, hw, q, hq⟩ := hL.cover (cons b p)
    cases w with
    | nil => exact absurd hw h0
    | cons c w =>
      rw [pre_cons, cons_inj] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨w, List.mem_filterMap.2 ⟨_, hw, strip_eq_some.2 rfl⟩, q, rfl⟩
  pairwise := by
    refine hL.pairwise.filterMap _ ?_
    intro a a' hab x hx y hy
    rw [strip_eq_some] at hx hy
    subst hx hy
    exact ⟨fun h => hab.1 (List.cons_prefix_cons.2 ⟨rfl, h⟩),
      fun h => hab.2 (List.cons_prefix_cons.2 ⟨rfl, h⟩)⟩

private theorem exists_tree_of_le : ∀ (n : ℕ) (L : List (List Bool)), IsCode L →
    (∀ w ∈ L, w.length ≤ n) → ∃ R : PrefixTree, L.Perm R.leaves
  | 0, L, hL, hn => by
    obtain ⟨w, hw, -⟩ := hL.cover fun _ => false
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hn w hw))
    exact ⟨.leaf, by rw [eq_of_nil_mem hL.pairwise hw]; rfl⟩
  | n + 1, L, hL, hn => by
    by_cases h0 : [] ∈ L
    · exact ⟨.leaf, by rw [eq_of_nil_mem hL.pairwise h0]; rfl⟩
    · have hb : ∀ b, ∀ x ∈ L.filterMap (strip b), x.length ≤ n := by
        intro b x hx
        obtain ⟨a, ha, hax⟩ := List.mem_filterMap.1 hx
        rw [strip_eq_some] at hax
        have := hn a ha
        rw [hax] at this
        simpa using this
      obtain ⟨R0, h0'⟩ := exists_tree_of_le n _ (hL.tails h0 false) (hb false)
      obtain ⟨R1, h1'⟩ := exists_tree_of_le n _ (hL.tails h0 true) (hb true)
      exact ⟨.node R0 R1, (perm_split h0).trans ((h0'.map _).append (h1'.map _))⟩

/-- Every complete prefix code lists the leaf addresses of some tree. -/
theorem IsCode.exists_tree {L : List (List Bool)} (h : IsCode L) :
    ∃ R : PrefixTree, L.Perm R.leaves :=
  exists_tree_of_le _ L h fun _ hw => List.le_sum_of_mem (List.mem_map_of_mem hw)

/-! ### Ordered codes -/

/-- `L` lists the leaf addresses of `R` in the order `σ`: its `p`-th word is the address of the
leaf `σ p`. -/
def Orders (L : List (List Bool)) (R : PrefixTree) (σ : Equiv.Perm (Fin R.size)) : Prop :=
  L = List.ofFn (fun p => R.addr (σ p))

/-- The leaf addresses of `R`, from left to right, list the leaves of `R` in the identity
order. -/
theorem orders_leaves (R : PrefixTree) : Orders R.leaves R 1 :=
  R.ofFn_addr.symm

theorem orders_ofFn (R : PrefixTree) (σ : Equiv.Perm (Fin R.size)) :
    Orders (List.ofFn fun p => R.addr (σ p)) R σ :=
  rfl

namespace Orders

variable {L : List (List Bool)} {R : PrefixTree} {σ : Equiv.Perm (Fin R.size)}

theorem length_eq (h : Orders L R σ) : L.length = R.size := by
  rw [h, List.length_ofFn]

theorem getD_eq (h : Orders L R σ) (p : Fin R.size) : L.getD p [] = R.addr (σ p) := by
  subst h
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- An ordered code is a rearrangement of the leaf addresses. -/
theorem perm (h : Orders L R σ) : L.Perm R.leaves := by
  rw [h]
  exact (Equiv.Perm.ofFn_comp_perm σ R.addr).trans (List.Perm.of_eq R.ofFn_addr)

theorem isCode (h : Orders L R σ) : IsCode L :=
  R.isCode.perm h.perm.symm

/-- A code lists the leaves of at most one tree, in at most one order. -/
theorem unique {R' : PrefixTree} {σ' : Equiv.Perm (Fin R'.size)} (h : Orders L R σ)
    (h' : Orders L R' σ') : R = R' ∧ HEq σ σ' := by
  obtain rfl : R = R' := PrefixTree.eq_of_perm (h.perm.symm.trans h'.perm)
  refine ⟨rfl, heq_of_eq ?_⟩
  have := h.symm.trans h'
  rw [List.ofFn_inj] at this
  exact Equiv.ext fun p => R.addr_injective (congrFun this p)

/-- Reordering an ordered code by `τ` composes its order with `τ`. -/
theorem comp (h : Orders L R σ) (τ : Equiv.Perm (Fin R.size)) :
    Orders (List.ofFn (fun p : Fin R.size => L.getD (τ p) [])) R (σ * τ) := by
  unfold Orders
  congr 1
  funext p
  rw [h.getD_eq]
  rfl

end Orders

/-- A list without repetitions that is a rearrangement of the leaf addresses of `R` lists them in
some order. -/
theorem exists_orders_of_perm {L : List (List Bool)} {R : PrefixTree} (hL : L.Nodup)
    (h : L.Perm R.leaves) : ∃ σ, Orders L R σ := by
  have hlen : L.length = R.size := by rw [h.length_eq, PrefixTree.length_leaves]
  have hmem : ∀ p : Fin R.size, ∃ j : Fin R.size, R.addr j = L[(p : ℕ)]'(by omega) :=
    fun p => PrefixTree.mem_leaves_iff.1 (h.subset (List.getElem_mem _))
  choose f hf using hmem
  have hinj : Function.Injective f := fun p p' e => by
    have : L[(p : ℕ)]'(by omega) = L[(p' : ℕ)]'(by omega) := by rw [← hf p, ← hf p', e]
    exact Fin.ext ((hL.getElem_inj_iff).1 this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro n h1 h2
  simp [hf]

/-- Every complete prefix code lists the leaves of a tree in some order. -/
theorem IsCode.exists_orders {L : List (List Bool)} (h : IsCode L) : ∃ R σ, Orders L R σ := by
  obtain ⟨R, hR⟩ := h.exists_tree
  exact ⟨R, exists_orders_of_perm h.nodup hR⟩

/-! ### Splitting a word of a code -/

/-- Replace the `i`-th word of `L` by its two one-bit extensions. -/
def splitAt (L : List (List Bool)) (i : ℕ) : List (List Bool) :=
  L.take i ++ [L.getD i [] ++ [false], L.getD i [] ++ [true]] ++ L.drop (i + 1)

theorem length_splitAt {L : List (List Bool)} {i : ℕ} (h : i < L.length) :
    (splitAt L i).length = L.length + 1 := by
  simp [splitAt]
  omega

/-- Splitting the `i`-th leaf of a tree splits the `i`-th word of its list of leaf addresses. -/
theorem PrefixTree.leaves_split_eq (T : PrefixTree) (i : ℕ) (h : i < T.size) :
    (T.split i).leaves = splitAt T.leaves i := by
  rw [leaves_split h, splitAt, List.getD_eq_getElem _ _ (by simpa using h)]

private theorem getElem?_splitAt {L : List (List Bool)} {i : ℕ} (hi : i < L.length) (n : ℕ) :
    (splitAt L i)[n]? =
      if n < i then L[n]? else if n = i then some (L.getD i [] ++ [false])
      else if n = i + 1 then some (L.getD i [] ++ [true]) else L[n - 1]? := by
  unfold splitAt
  rw [List.append_assoc, List.getElem?_append]
  have ht : (L.take i).length = i := by simp; omega
  rw [ht]
  split_ifs with h1 h2 h3
  · simp [h1]
  · subst h2; simp
  · subst h3; simp
  · rw [List.getElem?_append, List.getElem?_drop]
    simp only [List.length_cons, List.length_nil, show ¬ n - i < 2 by omega, ↓reduceIte]
    congr 1
    omega

private theorem ins_val {k : ℕ} (j l : Fin k) (b : Bool) :
    (ins j l b : ℕ) =
      if (l : ℕ) < j then (l : ℕ) else if (j : ℕ) < l then (l : ℕ) + 1
      else if b then (j : ℕ) + 1 else (j : ℕ) := by
  unfold ins
  simp only [Fin.lt_def]
  split_ifs <;> simp

private theorem getElem?_eq_some_getD {L : List (List Bool)} {n : ℕ} (h : n < L.length) :
    L[n]? = some (L.getD n []) := by
  rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]

/-- The entry of a split list at the index `ins j l b`. -/
private theorem getElem?_splitAt_ins {L : List (List Bool)} {k : ℕ} (hk : L.length = k)
    (j l : Fin k) (b : Bool) :
    (splitAt L j)[(ins j l b : ℕ)]? =
      some (if l = j then L.getD j [] ++ [b] else L.getD l []) := by
  have hj : (j : ℕ) < L.length := hk ▸ j.2
  have hl : (l : ℕ) < L.length := hk ▸ l.2
  rw [getElem?_splitAt hj, ins_val]
  rcases lt_trichotomy (l : ℕ) j with h | h | h
  · have hne : l ≠ j := fun e => by subst e; omega
    simp only [h, ↓reduceIte, hne]
    exact getElem?_eq_some_getD hl
  · obtain rfl : l = j := Fin.ext h
    have a1 : ¬ (l : ℕ) + 1 < l := by omega
    have a2 : (l : ℕ) + 1 ≠ l := by omega
    cases b <;> simp only [lt_irrefl, a1, a2, ↓reduceIte, Bool.false_eq_true]
  · have hne : l ≠ j := fun e => by subst e; omega
    have h1 : ¬ (l : ℕ) < j := by omega
    have h1' : ¬ (l : ℕ) + 1 < j := by omega
    have h2 : (l : ℕ) + 1 ≠ j := by omega
    have h3 : (l : ℕ) + 1 ≠ j + 1 := by omega
    simp only [h, h1, h1', h2, h3, hne, ↓reduceIte, Nat.add_sub_cancel]
    exact getElem?_eq_some_getD hl

/-- Splitting the `p`-th word of a code that lists the leaves of `R` in the order `σ` gives a code
that lists the leaves of `R.split (σ p)` in the order `dbl σ p`. -/
theorem Orders.split {L : List (List Bool)} {R : PrefixTree} {σ : Equiv.Perm (Fin R.size)}
    (h : Orders L R σ) (p : Fin R.size) :
    Orders (splitAt L p) (R.split (σ p))
      (Equiv.permCongr (finCongr (PrefixTree.size_split (σ p).2).symm) (dbl σ p)) := by
  have hL := h.length_eq
  unfold Orders
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_ofFn]
  by_cases hn : n < (R.split (σ p)).size
  · simp only [hn, ↓reduceDIte]
    have hn' : n < R.size + 1 := by rwa [PrefixTree.size_split (σ p).2] at hn
    obtain ⟨l, b, hq⟩ := ins_surjective p ⟨n, hn'⟩
    have e : (ins p l b : ℕ) = n := congrArg Fin.val hq
    have rhs : Equiv.permCongr (finCongr (PrefixTree.size_split (σ p).2).symm) (dbl σ p) ⟨n, hn⟩ =
        finCongr (PrefixTree.size_split (σ p).2).symm (ins (σ p) (σ l) b) := by
      rw [Equiv.permCongr_apply, ← dbl_ins σ p l b]
      congr 2
      exact Fin.ext (by simp [e])
    rw [rhs]
    have : some ((R.split (σ p)).addr
        (finCongr (PrefixTree.size_split (σ p).2).symm (ins (σ p) (σ l) b)))
        = (R.split (σ p)).leaves[(ins (σ p) (σ l) b : ℕ)]? := by
      simp [PrefixTree.addr]
    rw [this, PrefixTree.leaves_split_eq _ _ (σ p).2,
      getElem?_splitAt_ins (PrefixTree.length_leaves R), ← e,
      getElem?_splitAt_ins hL, h.getD_eq, h.getD_eq, PrefixTree.getD_leaves, PrefixTree.getD_leaves]
    simp only [σ.injective.eq_iff]
  · simp only [hn, ↓reduceDIte]
    rw [List.getElem?_eq_none]
    rw [length_splitAt (by omega)]
    rw [PrefixTree.size_split (σ p).2] at hn
    omega

/-! ### Images of trees -/

/-- `g` follows a prefix rule on the cone of every leaf of `T`. -/
def Fine (g : Cantor → Cantor) (T : PrefixTree) : Prop :=
  ∀ w ∈ T.leaves, ∃ v, Rule g w v

private theorem eq_nil_of_pre {r : List Bool} (h : ∀ q, q = pre r q) : r = [] := by
  cases r with
  | nil => rfl
  | cons c r =>
    have := congrFun (h fun _ => !c) 0
    simp at this

private theorem eq_of_forall_pre {v v' : List Bool} (hle : v.length ≤ v'.length)
    (e : ∀ q, pre v q = pre v' q) : v = v' := by
  obtain ⟨r, rfl, -⟩ := pre_eq_pre_of_le hle (e fun _ => false)
  have : r = [] := eq_nil_of_pre fun q => by
    have := e q
    rw [pre_append, pre_inj] at this
    exact this
  simp [this]

/-- A map follows at most one rule on the cone of a given word. -/
theorem rule_unique {f : Cantor → Cantor} {w v v' : List Bool} (h : Rule f w v)
    (h' : Rule f w v') : v = v' := by
  have e : ∀ q, pre v q = pre v' q := fun q => (h q).symm.trans (h' q)
  rcases le_total v.length v'.length with hle | hle
  · exact eq_of_forall_pre hle e
  · exact (eq_of_forall_pre hle fun q => (e q).symm).symm

open Classical in
/-- The word that replaces the prefix `w` under `g`: the word `v` such that `g` follows the rule
`w ↦ v`, if there is one, and `w` itself otherwise. -/
noncomputable def img (g : Cantor → Cantor) (w : List Bool) : List Bool :=
  if h : ∃ v, Rule g w v then h.choose else w

theorem rule_img {g : Cantor → Cantor} {w : List Bool} (h : ∃ v, Rule g w v) :
    Rule g w (img g w) := by
  unfold img
  split_ifs
  exact h.choose_spec

theorem img_eq {g : Cantor → Cantor} {w v : List Bool} (h : Rule g w v) : img g w = v :=
  rule_unique (rule_img ⟨v, h⟩) h

theorem img_append {g : Cantor → Cantor} {w : List Bool} (h : ∃ v, Rule g w v) (r : List Bool) :
    img g (w ++ r) = img g w ++ r :=
  img_eq ((rule_img h).append r)

theorem Fine.split {g : Cantor → Cantor} {T : PrefixTree} (h : Fine g T) (i : ℕ) :
    Fine g (T.split i) := by
  by_cases hi : i < T.size
  · intro w hw
    rw [PrefixTree.leaves_split hi] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hw | rfl | rfl) | hw
    · exact h w (List.mem_of_mem_take hw)
    · obtain ⟨v, hv⟩ := h _ (List.getElem_mem _)
      exact ⟨_, hv.append _⟩
    · obtain ⟨v, hv⟩ := h _ (List.getElem_mem _)
      exact ⟨_, hv.append _⟩
    · exact h w (List.mem_of_mem_drop hw)
  · rwa [PrefixTree.split_of_size_le (not_lt.1 hi)]

theorem Fine.of_refines {g : Cantor → Cantor} {T U : PrefixTree} (h : Fine g T) (hU : U.Refines T) :
    Fine g U := by
  intro v hv
  obtain ⟨w, hw, r, rfl⟩ := hU.leaves v hv
  obtain ⟨z, hz⟩ := h w hw
  exact ⟨z ++ r, hz.append r⟩

theorem Fine.of_splitReach {g : Cantor → Cantor} {T U : PrefixTree} (h : Fine g T)
    (hU : PrefixTree.SplitReach T U) : Fine g U := by
  induction hU with
  | refl => exact h
  | step _ i _ ih => exact ih.split i

theorem fine_full {g : Cantor → Cantor} {n : ℕ} (h : Uniform g n) : Fine g (PrefixTree.full n) :=
  fun w hw => h w (PrefixTree.mem_leaves_full.1 hw)

private theorem not_prefix_img {s : Equiv.Perm Cantor} {a b : List Bool} (ha : ∃ v, Rule s a v)
    (hb : ∃ v, Rule s b v) (h : Incomp a b) : ¬ img s a <+: img s b := by
  rintro ⟨t, ht⟩
  let q : Cantor := fun _ => false
  have e : s (pre b q) = s (pre a (pre t q)) := by
    rw [rule_img hb, ← ht, pre_append, rule_img ha]
  have e' := s.injective e
  rcases prefix_or_prefix_of_take (p := pre b q) (a := a) (b := b)
    (by rw [e', take_pre]) (take_pre b q) with h' | h'
  · exact h.1 h'
  · exact h.2 h'

private theorem incomp_img {s : Equiv.Perm Cantor} {a b : List Bool} (ha : ∃ v, Rule s a v)
    (hb : ∃ v, Rule s b v) (h : Incomp a b) : Incomp (img s a) (img s b) :=
  ⟨not_prefix_img ha hb h, not_prefix_img hb ha h.symm⟩

/-- If a permutation follows a prefix rule on the cone of every word of a complete prefix code,
then the replacement words form a complete prefix code. -/
theorem isCode_map {s : Equiv.Perm Cantor} {L : List (List Bool)} (hL : IsCode L)
    (hs : ∀ w ∈ L, ∃ v, Rule s w v) : IsCode (L.map (img s)) where
  cover p := by
    obtain ⟨w, hw, q, hq⟩ := hL.cover (s⁻¹ p)
    refine ⟨img s w, List.mem_map.2 ⟨w, hw, rfl⟩, q, ?_⟩
    rw [← rule_img (hs w hw) q, ← hq]
    simp
  pairwise := List.pairwise_map.2
    (hL.pairwise.imp_of_mem fun ha hb hab => incomp_img (hs _ ha) (hs _ hb) hab)

/-- The image of the leaves of a tree under a permutation that follows a prefix rule on each leaf
is a complete prefix code. -/
theorem isCode_image {g : Equiv.Perm Cantor} {T : PrefixTree} (h : Fine g T) :
    IsCode (T.leaves.map (img g)) :=
  isCode_map T.isCode h

/-- If `g` acts by prefix replacement on the leaf cones of `T` and `i < T.size`, then the images
of the leaves of `T.split i` are the images of the leaves of `T` with the `i`-th one split. -/
theorem image_split {g : Cantor → Cantor} {T : PrefixTree} {i : ℕ} (h : Fine g T)
    (hi : i < T.size) :
    (T.split i).leaves.map (img g) = splitAt (T.leaves.map (img g)) i := by
  have hi' : i < T.leaves.length := by simpa using hi
  have hw := h _ (List.getElem_mem hi')
  rw [PrefixTree.leaves_split_eq T i hi]
  simp only [splitAt, List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil,
    List.getD_eq_getElem T.leaves [] hi',
    List.getD_eq_getElem (T.leaves.map (img g)) [] (by simpa using hi), List.getElem_map,
    img_append hw]

/-- If `g` follows a rule on every leaf of `T` and so does `s * g`, then `s` follows a rule on
every image word, and the images under `s * g` are the images under `s` of the images under
`g`. -/
theorem img_mul {s g : Equiv.Perm Cantor} {T : PrefixTree} (hg : Fine g T) (hsg : Fine ⇑(s * g) T) :
    (∀ w ∈ T.leaves, ∃ v, Rule s (img g w) v) ∧
      T.leaves.map (img ⇑(s * g)) = (T.leaves.map (img g)).map (img s) := by
  have key : ∀ w ∈ T.leaves, Rule s (img g w) (img ⇑(s * g) w) := by
    intro w hw q
    rw [← rule_img (hg w hw) q, ← rule_img (hsg w hw) q]
    rfl
  refine ⟨fun w hw => ⟨_, key w hw⟩, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left fun w hw => (img_eq (key w hw)).symm

/-- Two permutations that follow the same rule on the cone of every word of a complete prefix
code are equal. -/
theorem IsCode.eq_of_rules {f g : Equiv.Perm Cantor} {L : List (List Bool)} (hL : IsCode L)
    (h : ∀ w ∈ L, ∃ v, Rule f w v ∧ Rule g w v) : f = g := by
  ext p : 1
  obtain ⟨w, hw, q, rfl⟩ := hL.cover p
  obtain ⟨v, hf, hg⟩ := h w hw
  rw [hf, hg]

/-- Two permutations that follow the same rule on the cone of every leaf of a tree are equal. -/
theorem eq_of_rules {f g : Equiv.Perm Cantor} {T : PrefixTree}
    (h : ∀ i, ∃ v, Rule f (T.addr i) v ∧ Rule g (T.addr i) v) : f = g :=
  T.isCode.eq_of_rules fun w hw => by
    obtain ⟨i, rfl⟩ := PrefixTree.mem_leaves_iff.1 hw
    exact h i

end ThompsonV
