/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinaryHeap
public import Mathlib.Data.Multiset.AddSub

/-!
# Configurable-arity min-heaps

This file defines a min-heap backed by a contiguous level-order array. A requested arity below
two is normalized to two. For arity `d`, the parent of nonroot index `i` is `(i - 1) / d`, and
the child with zero-based offset `k` is `d * i + k + 1`.

Insertion appends once and sifts along the genuine `d`-ary ancestor path. Extraction moves the
last entry to the root and sifts it down along a single `d`-ary child path, choosing the smallest
valid child at each step. The representation stores exactly one array entry per multiset
occurrence, plus one natural-number arity field and proofs erased by Lean's compiler.

At arity two this is the binary heap of `BinaryHeap`: the parent and child maps, the order
invariants and the sift procedures coincide (`heapParent_eq_daryParent_two`,
`heapOrdered_iff_daryHeapOrdered_two`, `siftUp_eq_darySiftUp_two`,
`siftDown_eq_darySiftDown_two`), and `MinHeap.toDary`
carries a binary heap to an arity-two heap with the same array, commuting with insertion and
extraction (`MinHeap.toDary_push`, `MinHeap.toDary_extractMin`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

set_option autoImplicit false

universe u

/-- **Normalized heap arity.** The normalized arity of a requested arity $r \in \mathbb{N}$ is
$\max(2, r)$: the requested arities $0$ and $1$ become $2$ (the binary-heap policy), and every
$r \ge 2$ is left unchanged. -/
def normalizedArity (requested : Nat) : Nat := max 2 requested

/-- **Normalized arities are at least two.** For every natural number $r$, the normalized arity
$\max(2, r)$ of $r$ is at least $2$. -/
theorem normalizedArity_valid (requested : Nat) : 2 ≤ normalizedArity requested := by
  simp [normalizedArity]

/-- **Normalization leaves a valid arity unchanged.** For every natural number $d \ge 2$, the
normalized arity $\max(2, d)$ of $d$ equals $d$. -/
@[simp] theorem normalizedArity_eq {d : Nat} (hd : 2 ≤ d) : normalizedArity d = d := by
  simp [normalizedArity, hd]

/-- **Parent index in a $d$-ary tree.** For natural numbers $d$ and $i$, the $d$-ary parent of $i$
is $\lfloor (i - 1)/d \rfloor$, computed in the natural numbers: $i - 1$ is truncated at $0$, so
the parent of $0$ is $0$, and division by $0$ gives $0$.

This is the parent index when a $d$-ary tree is stored in level order in an array with its root
at index $0$. -/
def daryParent (d i : Nat) : Nat := (i - 1) / d

/-- **Child index in a $d$-ary heap array.** For natural numbers $d$, $i$ and $k$, the child of
index $i$ with zero-based offset $k$ in a contiguous level-order $d$-ary tree is the index
$d i + k + 1$. -/
def daryChild (d i k : Nat) : Nat := d * i + k + 1

/-- **The parent of a $d$-ary child.** Let $d$, $i$ and $k$ be natural numbers with $d \ge 2$ and
$k < d$. Then the $d$-ary parent of the child of $i$ with zero-based offset $k$, that is, of the
index $di + k + 1$, is $i$. -/
theorem daryParent_child {d i k : Nat} (_hd : 2 ≤ d) (hk : k < d) :
    daryParent d (daryChild d i k) = i := by
  simp only [daryParent, daryChild]
  rw [show d * i + k + 1 - 1 = d * i + k by omega]
  apply Nat.div_eq_of_lt_le
  · simp [Nat.mul_comm]
  · simp only [Nat.add_mul]
    rw [Nat.mul_comm d i]
    omega

/-- **A $d$-ary parent has a smaller index.** Let $d$ and $i$ be natural numbers with $d \ge 2$ and
$i > 0$. Then the $d$-ary parent of $i$ is strictly less than $i$. -/
theorem daryParent_lt {d i : Nat} (_hd : 2 ≤ d) (hi : 0 < i) :
    daryParent d i < i := by
  unfold daryParent
  have hdiv : (i - 1) / d ≤ i - 1 := Nat.div_le_self _ _
  omega

/-- **The $d$-ary parent of a valid index is valid.** Let $d \ge 2$ be a natural number, let $a$ be
an array over any type, write $|a|$ for its size, and let $i$ be an index with $0 < i < |a|$.
Then the $d$-ary parent of $i$ is also less than $|a|$. -/
theorem daryParent_lt_size {α : Type u} (d : Nat) (hd : 2 ≤ d)
    (a : Array α) (i : Nat) (hi : i < a.size) (hpos : 0 < i) :
    daryParent d i < a.size :=
  (daryParent_lt hd hpos).trans hi

/-- **$d$-ary heap order.** Let $d$ be a natural number and $a = (a_0, \dots, a_{n-1})$ an array
with entries in a type carrying a relation $\le$. The array $a$ is $d$-ary heap ordered when
$d \ge 2$ and every nonroot entry is at least the entry at its parent index:
$a_{\lfloor (i-1)/d \rfloor} \le a_i$ for every index $i$ with $0 < i < n$. -/
structure DaryHeapOrdered {α : Type u} [LE α] (d : Nat) (a : Array α) : Prop where
  arity_valid : 2 ≤ d
  parent_le : ∀ i (hi : i < a.size), (hpos : 0 < i) →
    a[daryParent d i]'(daryParent_lt_size d arity_valid a i hi hpos) ≤ a[i]

/-- **Arrays ready for $d$-ary sift-up.** Let $a = (a_0, \dots, a_{|a|-1})$ be an array over a
type with a relation $\le$, let $d$ and $i$ be natural numbers, and write
$p(j) = \lfloor (j-1)/d \rfloor$ for the parent of an index $j > 0$. The array $a$ is ready for
sift-up at $i$ when $d \ge 2$, $i < |a|$, $a_{p(j)} \le a_j$ for every $0 < j < |a|$ with
$j \ne i$, and, if $i > 0$, $a_{p(i)} \le a_j$ for every $0 < j < |a|$ with $p(j) = i$.

So the only edge that may violate heap order is the one entering $i$, and the parent of $i$ is
no greater than the children of $i$. -/
structure DarySiftUpReady {α : Type u} [LE α]
    (d : Nat) (a : Array α) (i : Nat) : Prop where
  arity_valid : 2 ≤ d
  index_valid : i < a.size
  ordered_except : ∀ j (hj : j < a.size), (hjpos : 0 < j) → j ≠ i →
    a[daryParent d j]'(daryParent_lt_size d arity_valid a j hj hjpos) ≤ a[j]
  parent_below_children : ∀ j (hj : j < a.size), (hjpos : 0 < j) →
    daryParent d j = i → (hipos : 0 < i) →
    a[daryParent d i]'(daryParent_lt_size d arity_valid a i index_valid hipos) ≤ a[j]

/-- **$d$-ary sift-up.** Let $d \ge 2$, let $a$ be an array over a linearly ordered type, of length
$|a|$ with entries $a_0, \dots, a_{|a|-1}$, let $i$ be a natural number, and write
$p(i) = \lfloor (i-1)/d \rfloor$ for the parent of $i > 0$. The sift-up of $a$ from $i$ is defined
recursively: if $0 < i < |a|$ and $a_i < a_{p(i)}$, it is the sift-up from $p(i)$ of the array
obtained from $a$ by swapping the entries at positions $i$ and $p(i)$; otherwise it is $a$. -/
def darySiftUp {α : Type u} [LinearOrder α]
    (a : Array α) (i d : Nat) (hd : 2 ≤ d) : Array α :=
  if hi : i < a.size then
    if hpos : 0 < i then
      let p := daryParent d i
      if hlt : a[i] < a[p]'(daryParent_lt_size d hd a i hi hpos) then
        darySiftUp (a.swap i p hi (daryParent_lt_size d hd a i hi hpos)) p d hd
      else
        a
    else
      a
  else
    a
termination_by i
decreasing_by
  exact daryParent_lt hd hpos

/-- **Sifting up permutes the array.** Let $d \ge 2$, let $a$ be an array over a linearly ordered
type and let $i$ be a natural number. The array obtained from $a$ by $d$-ary sift-up from index $i$
is a permutation of $a$. -/
theorem darySiftUp_perm {α : Type u} [LinearOrder α]
    (a : Array α) (i d : Nat) (hd : 2 ≤ d) :
    (darySiftUp a i d hd).Perm a := by
  induction i using Nat.strong_induction_on generalizing a with
  | ind i ih =>
    rw [darySiftUp]
    split
    · split
      · dsimp only
        split
        · exact (ih (daryParent d i) (daryParent_lt hd ‹0 < i›) _).trans
            (Array.swap_perm _ _)
        · exact Array.Perm.refl _
      · exact Array.Perm.refl _
    · exact Array.Perm.refl _

/-- **Sifting up preserves the multiset of entries.** Let $d \ge 2$, let $a$ be an array over a
linearly ordered type and let $i$ be a natural number. The array obtained from $a$ by $d$-ary
sift-up from index $i$ has the same multiset of entries as $a$. -/
theorem darySiftUp_multiset {α : Type u} [LinearOrder α]
    (a : Array α) (i d : Nat) (hd : 2 ≤ d) :
    (↑(darySiftUp a i d hd).toList : Multiset α) = (↑a.toList : Multiset α) :=
  Multiset.coe_eq_coe.mpr (darySiftUp_perm a i d hd).toList

/-- **The root of a $d$-ary heap-ordered array is a minimum.** Let $\alpha$ be a linearly ordered
type, let $d \ge 2$, and let $a$ be an array of elements of $\alpha$ that is $d$-ary
heap-ordered. Then $a_0 \le a_i$ for every index $i$ smaller than the size of $a$. -/
theorem DaryHeapOrdered.root_le {α : Type u} [LinearOrder α]
    {d : Nat} (hd : 2 ≤ d) {a : Array α} (h : DaryHeapOrdered d a)
    (i : Nat) (hi : i < a.size) : a[0]'(by omega) ≤ a[i] := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hzero : i = 0
    · subst i
      exact le_rfl
    · have hpos : 0 < i := by omega
      exact (ih (daryParent d i) (daryParent_lt hd hpos)
        (daryParent_lt_size d hd a i hi hpos)).trans (h.parent_le i hi hpos)

private theorem darySiftUpReady_swap {α : Type u} [LinearOrder α]
    (d : Nat) (a : Array α) (i : Nat) (h : DarySiftUpReady d a i)
    (hpos : 0 < i)
    (hlt : a[i]'h.index_valid <
      a[daryParent d i]'(daryParent_lt_size d h.arity_valid a i h.index_valid hpos)) :
    DarySiftUpReady d
      (a.swap i (daryParent d i) h.index_valid
        (daryParent_lt_size d h.arity_valid a i h.index_valid hpos))
      (daryParent d i) := by
  let p := daryParent d i
  have hp : p < a.size := daryParent_lt_size d h.arity_valid a i h.index_valid hpos
  have hpi : p < i := daryParent_lt h.arity_valid hpos
  refine {
    arity_valid := h.arity_valid
    index_valid := ?_
    ordered_except := ?_
    parent_below_children := ?_
  }
  · simpa [p] using hp
  · intro j hj hjpos hjne
    have hja : j < a.size := by simpa [p] using hj
    have hjp : j ≠ p := by simpa [p] using hjne
    by_cases hji : j = i
    · subst j
      simp [hlt.le]
    · by_cases hparenti : daryParent d j = i
      · have hold := h.parent_below_children j hja hjpos hparenti hpos
        simpa only [Array.getElem_swap, hparenti, hji, hjp, p, ite_true, ite_false]
          using hold
      · by_cases hparentp : daryParent d j = p
        · have hold := h.ordered_except j hja hjpos hji
          have hold' : a[p]'hp ≤ a[j] := by simpa only [hparentp] using hold
          have hchain := hlt.le.trans hold'
          simpa only [Array.getElem_swap, hparenti, hparentp, hji, hjp, hpi.ne, p,
            ite_true, ite_false] using hchain
        · have hold := h.ordered_except j hja hjpos hji
          rw [Array.getElem_swap_of_ne hparenti hparentp,
            Array.getElem_swap_of_ne hji hjp]
          exact hold
  · intro j hj hjpos hparent hppos
    have hja : j < a.size := by simpa [p] using hj
    have hparent' : daryParent d j = p := by simpa [p] using hparent
    have hppos' : 0 < p := by simpa [p] using hppos
    have hpParentLt := daryParent_lt h.arity_valid hppos'
    have hppi : daryParent d p ≠ i := by omega
    by_cases hji : j = i
    · subst j
      have hold := h.ordered_except p hp hppos' (by omega)
      rw [Array.getElem_swap_of_ne hppi hpParentLt.ne, Array.getElem_swap_left]
      simpa only [p] using hold
    · have hjp : j ≠ p := by
        intro heq
        subst j
        exact (daryParent_lt h.arity_valid hppos').ne hparent'
      have hold := h.ordered_except j hja hjpos (by omega)
      have hold' : a[p]'hp ≤ a[j] := by simpa only [hparent'] using hold
      have parentEdge := h.ordered_except p hp hppos' (by omega)
      have hchain := parentEdge.trans hold'
      rw [Array.getElem_swap_of_ne hppi hpParentLt.ne,
        Array.getElem_swap_of_ne hji hjp]
      simpa only [p] using hchain

private theorem DarySiftUpReady.ordered_of_not_lt {α : Type u} [LinearOrder α]
    {d : Nat} {a : Array α} {i : Nat} (h : DarySiftUpReady d a i)
    (hpos : 0 < i)
    (hnlt : ¬a[i]'h.index_valid <
      a[daryParent d i]'(daryParent_lt_size d h.arity_valid a i h.index_valid hpos)) :
    DaryHeapOrdered d a := by
  refine { arity_valid := h.arity_valid, parent_le := ?_ }
  intro j hj hjpos
  if hji : j = i then
    subst j
    exact le_of_not_gt hnlt
  else
    exact h.ordered_except j hj hjpos hji

private theorem DarySiftUpReady.ordered_at_root {α : Type u} [LinearOrder α]
    {d : Nat} {a : Array α} (h : DarySiftUpReady d a 0) :
    DaryHeapOrdered d a := by
  refine { arity_valid := h.arity_valid, parent_le := ?_ }
  intro j hj hjpos
  exact h.ordered_except j hj hjpos (Nat.ne_of_gt hjpos)

/-- **Sift-up restores $d$-ary heap order.** Let $a$ be an array over a linearly ordered type,
of length $|a|$ with entries $a_0, \dots, a_{|a|-1}$, let $d$ and $i$ be natural numbers, and
write $p(j) = \lfloor (j-1)/d \rfloor$ for the parent of an index $j > 0$. Suppose $a$ is ready
for sift-up at $i$: $d \ge 2$, $i < |a|$, $a_{p(j)} \le a_j$ for every $0 < j < |a|$ with
$j \ne i$, and, if $i > 0$, $a_{p(i)} \le a_j$ for every $0 < j < |a|$ with $p(j) = i$. Then the
array $b$, of length $|b|$ with entries $b_0, \dots, b_{|b|-1}$, obtained from $a$ by $d$-ary
sift-up from index $i$ is $d$-ary heap ordered: $b_{p(j)} \le b_j$ for every $0 < j < |b|$. -/
theorem darySiftUp_ordered {α : Type u} [LinearOrder α]
    (d : Nat) (a : Array α) (i : Nat) (h : DarySiftUpReady d a i) :
    DaryHeapOrdered d (darySiftUp a i d h.arity_valid) := by
  induction i using Nat.strong_induction_on generalizing a with
  | ind i ih =>
    rw [darySiftUp]
    split
    · split
      · dsimp only
        split
        · have hlt' : a[i]'h.index_valid <
            a[daryParent d i]'(daryParent_lt_size d h.arity_valid a i
              h.index_valid ‹0 < i›) := by
            assumption
          apply ih (daryParent d i) (daryParent_lt h.arity_valid ‹0 < i›)
          exact darySiftUpReady_swap d a i h ‹0 < i› hlt'
        · exact h.ordered_of_not_lt ‹0 < i› (by assumption)
      · have hi0 : i = 0 := by omega
        subst i
        exact h.ordered_at_root
    · exact False.elim (‹¬i < a.size› h.index_valid)

/-- **Pushing onto a $d$-ary heap leaves it ready for sifting up.** Let $\alpha$ be a linearly
ordered type, let $d \ge 2$, and let $a$ be an array over $\alpha$ that is $d$-ary heap ordered,
with size $|a|$. Then for every $x \in \alpha$, the array obtained by appending $x$ to $a$ is
ready for $d$-ary sifting up at index $|a|$, the position of $x$; in particular every nonroot
entry other than $x$ is at least its $d$-ary parent. -/
theorem daryPush_siftUpReady {α : Type u} [LinearOrder α]
    (d : Nat) (hd : 2 ≤ d) (a : Array α) (h : DaryHeapOrdered d a) (x : α) :
    DarySiftUpReady d (a.push x) a.size := by
  refine {
    arity_valid := hd
    index_valid := by simpa only [Array.size_push] using Nat.lt_succ_self a.size
    ordered_except := ?_
    parent_below_children := ?_
  }
  · intro j hj hjpos hjne
    have hjlt : j < a.size := by
      simp only [Array.size_push] at hj
      omega
    have hplt : daryParent d j < a.size := daryParent_lt_size d hd a j hjlt hjpos
    simpa only [Array.getElem_push_lt hjlt, Array.getElem_push_lt hplt] using
      h.parent_le j hjlt hjpos
  · intro j hj hjpos hp _
    have hpLt := daryParent_lt hd hjpos
    simp only [Array.size_push] at hj
    omega

/-- A child index is exactly a `daryChild` of its parent. -/
private theorem daryChild_of_parent {d i j : Nat} (hd : 2 ≤ d) (hjpos : 0 < j)
    (hp : daryParent d j = i) : ∃ k < d, j = daryChild d i k := by
  refine ⟨(j - 1) % d, Nat.mod_lt _ (by omega), ?_⟩
  have h := Nat.div_add_mod (j - 1) d
  simp only [daryParent] at hp
  rw [hp] at h
  simp only [daryChild]
  omega

/-- **Readiness for $d$-ary sift-down.** Let $a$ be an array over a type with a relation $\le$,
and let $d$ and $i$ be natural numbers. Write $|a|$ for the size of $a$ and $p(j)$ for the
$d$-ary parent of an index $j$. The array $a$ is ready for $d$-ary sifting down at $i$ when
$d \ge 2$, $i < |a|$, every index $j$ with $0 < j < |a|$ and $p(j) \ne i$ satisfies
$a_{p(j)} \le a_j$, and, if $i > 0$, every index $j$ with $0 < j < |a|$ and $p(j) = i$ satisfies
$a_{p(i)} \le a_j$.

Thus the only edges that may violate heap order leave $i$, and lifting a smallest child to $i$
keeps the edge entering $i$ ordered. -/
structure DarySiftDownReady {α : Type u} [LE α] (d : Nat) (a : Array α)
    (i : Nat) : Prop where
  arity_valid : 2 ≤ d
  index_valid : i < a.size
  ordered_except : ∀ j (hj : j < a.size), (hjpos : 0 < j) →
    daryParent d j ≠ i →
    a[daryParent d j]'(daryParent_lt_size d arity_valid a j hj hjpos) ≤ a[j]
  parent_below_children : ∀ j (hj : j < a.size), (hjpos : 0 < j) →
    daryParent d j = i → (hipos : 0 < i) →
    a[daryParent d i]'(daryParent_lt_size d arity_valid a i index_valid hipos) ≤
      a[j]

/-- **Smallest child among the offsets from $s$.** Let $a$ be an array over a linearly ordered
type, of length $|a|$, let $d$, $i$ and $s$ be natural numbers, and call $d i + k + 1$ the child
of $i$ at offset $k$. Scanning the offsets $s, s + 1, \dots, d - 1$, this returns the index of a
scanned child of $i$ below $|a|$ whose entry in $a$ is least among those, taking the smallest
offset among ties, or nothing if no scanned child index is below $|a|$. -/
def darySmallestChildFrom {α : Type u} [LinearOrder α]
    (a : Array α) (d i start : Nat) : Option Nat :=
  if hk : start < d then
    let c := daryChild d i start
    if hc : c < a.size then
      match darySmallestChildFrom a d i (start + 1) with
      | none => some c
      | some best =>
          if hbest : best < a.size then
            if a[best] < a[c] then some best else some c
          else
            some c
    else
      none
  else
    none
termination_by d - start
decreasing_by omega

/-- **Smallest child in a $d$-ary heap array.** Let $a$ be an array of length $|a|$ over a linearly
ordered type and let $d$ and $i$ be natural numbers. The children of $i$ are the indices
$d i + k + 1$ for $0 \le k < d$, and a child is valid when it is below $|a|$. The smallest child
of $i$ is the valid child of $i$ with the least entry, taking the smallest offset $k$ among ties,
or nothing if $i$ has no valid child. -/
def darySmallestChild {α : Type u} [LinearOrder α]
    (a : Array α) (d i : Nat) : Option Nat :=
  darySmallestChildFrom a d i 0

/-- A selected child index is a valid array index. -/
private theorem darySmallestChildFrom_valid {α : Type u} [LinearOrder α]
    {a : Array α} {d i start c : Nat}
    (h : darySmallestChildFrom a d i start = some c) : c < a.size := by
  induction hn : d - start using Nat.strong_induction_on generalizing start c with
  | _ n ih =>
    unfold darySmallestChildFrom at h
    split at h
    · cases hrest : darySmallestChildFrom a d i (start + 1) with
      | none =>
          simp only [hrest] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            assumption
          · contradiction
      | some best =>
          simp only [hrest] at h
          split at h
          · split at h
            · split at h
              · simp only [Option.some.injEq] at h
                subst h
                exact ih _ (by omega) hrest rfl
              · simp only [Option.some.injEq] at h
                subst h
                assumption
            · simp only [Option.some.injEq] at h
              subst h
              assumption
          · contradiction
    · contradiction

/-- **The smallest child is a valid index.** Let $a$ be an array of length $|a|$ over a linearly
ordered type and let $d$, $i$ and $c$ be natural numbers. If the smallest valid child of $i$ in
the $d$-ary heap array $a$ is $c$, then $c < |a|$. -/
theorem darySmallestChild_valid {α : Type u} [LinearOrder α]
    (a : Array α) (d i c : Nat) (h : darySmallestChild a d i = some c) :
    c < a.size :=
  darySmallestChildFrom_valid h

/-- A selected child has one of the scanned offsets as its child offset. -/
private theorem darySmallestChildFrom_offset {α : Type u} [LinearOrder α]
    {a : Array α} {d i start c : Nat}
    (h : darySmallestChildFrom a d i start = some c) :
    ∃ k, start ≤ k ∧ k < d ∧ c = daryChild d i k := by
  induction hn : d - start using Nat.strong_induction_on generalizing start c with
  | _ n ih =>
    unfold darySmallestChildFrom at h
    split at h
    · cases hrest : darySmallestChildFrom a d i (start + 1) with
      | none =>
          simp only [hrest] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨start, le_rfl, ‹start < d›, rfl⟩
          · contradiction
      | some best =>
          simp only [hrest] at h
          split at h
          · split at h
            · split at h
              · simp only [Option.some.injEq] at h
                subst h
                obtain ⟨k, hk1, hk2, hk3⟩ := ih _ (by omega) hrest rfl
                exact ⟨k, by omega, hk2, hk3⟩
              · simp only [Option.some.injEq] at h
                subst h
                exact ⟨start, le_rfl, ‹start < d›, rfl⟩
            · simp only [Option.some.injEq] at h
              subst h
              exact ⟨start, le_rfl, ‹start < d›, rfl⟩
          · contradiction
    · contradiction

/-- A selected child's parent is `i`. -/
private theorem darySmallestChild_parent {α : Type u} [LinearOrder α]
    {a : Array α} {d i c : Nat} (hd : 2 ≤ d)
    (h : darySmallestChild a d i = some c) : daryParent d c = i := by
  obtain ⟨k, -, hk, rfl⟩ := darySmallestChildFrom_offset h
  exact daryParent_child hd hk

/-- **The smallest child lies after its parent.** Let $d \ge 2$, let $a$ be an array over a
linearly ordered type and let $i$ and $c$ be natural numbers. If the smallest valid child of $i$
in the $d$-ary heap array $a$ is $c$, then $i < c$. -/
theorem darySmallestChild_gt {α : Type u} [LinearOrder α]
    {a : Array α} {d i c : Nat} (hd : 2 ≤ d)
    (h : darySmallestChild a d i = some c) : i < c := by
  obtain ⟨k, -, -, rfl⟩ := darySmallestChildFrom_offset h
  have hle : i ≤ d * i := Nat.le_mul_of_pos_left i (by omega)
  simp only [daryChild]
  omega

/-- A valid child in the scanned range guarantees a selection. -/
private theorem darySmallestChildFrom_isSome {α : Type u} [LinearOrder α]
    {a : Array α} {d i start k : Nat} (hstart : start ≤ k) (hk : k < d)
    (hc : daryChild d i k < a.size) :
    ∃ c, darySmallestChildFrom a d i start = some c := by
  induction hn : d - start using Nat.strong_induction_on generalizing start with
  | _ n ih =>
    unfold darySmallestChildFrom
    by_cases hstartd : start < d
    · rw [dite_eq_left hstartd]
      by_cases hcase : start = k
      · subst k
        rw [dite_eq_left hc]
        cases hrest : darySmallestChildFrom a d i (start + 1) with
        | none => exact ⟨daryChild d i start, by simp⟩
        | some best =>
            by_cases hbest : best < a.size
            · by_cases hcmp : a[best]'hbest < a[daryChild d i start]'hc
              · exact ⟨best, by simp [hbest, hcmp]⟩
              · exact ⟨daryChild d i start, by simp [hbest, hcmp]⟩
            · exact ⟨daryChild d i start, by simp [hbest]⟩
      · have hcstart : daryChild d i start < a.size := by
          by_contra hcon
          have hge : daryChild d i start ≤ daryChild d i k := by
            simp only [daryChild]
            omega
          omega
        rw [dite_eq_left hcstart]
        obtain ⟨c, hc'⟩ := ih (start := start + 1) _ (by omega) (by omega) rfl
        by_cases hbest : c < a.size
        · by_cases hcmp : a[c]'hbest < a[daryChild d i start]'hcstart
          · exact ⟨c, by simp [hc', hbest, hcmp]⟩
          · exact ⟨daryChild d i start, by simp [hc', hbest, hcmp]⟩
        · exact ⟨daryChild d i start, by simp [hc', hbest]⟩
    · omega

/-- The selected child is no greater than any scanned valid child. -/
private theorem darySmallestChildFrom_le {α : Type u} [LinearOrder α]
    {a : Array α} {d i start c : Nat}
    (h : darySmallestChildFrom a d i start = some c) :
    ∀ (k : Nat) (_hk : start ≤ k) (_hkd : k < d)
      (hc : daryChild d i k < a.size) (hcv : c < a.size),
      a[c]'hcv ≤ a[daryChild d i k]'hc := by
  induction hn : d - start using Nat.strong_induction_on generalizing start c with
  | _ n ih =>
    intro k hk hkd hc hcv
    unfold darySmallestChildFrom at h
    split at h
    · cases hrest : darySmallestChildFrom a d i (start + 1) with
      | none =>
          simp only [hrest] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            by_cases hcase : k = start
            · subst k
              exact le_rfl
            · exfalso
              obtain ⟨c', hc'⟩ :=
                darySmallestChildFrom_isSome (a := a) (d := d) (i := i)
                  (start := start + 1) (k := k) (by omega) hkd hc
              rw [hc'] at hrest
              contradiction
          · contradiction
      | some best =>
          simp only [hrest] at h
          have hbestv : best < a.size := darySmallestChildFrom_valid hrest
          have ihle := ih _ (by omega) hrest rfl
          by_cases hc0 : daryChild d i start < a.size
          · rw [dite_eq_left hc0] at h
            by_cases hbest0 : best < a.size
            · rw [dite_eq_left hbest0] at h
              by_cases hcmp : a[best]'hbest0 < a[daryChild d i start]'hc0
              · rw [ite_eq_left hcmp] at h
                simp only [Option.some.injEq] at h
                subst h
                by_cases hcase : k = start
                · subst k
                  exact le_of_lt hcmp
                · exact ihle k (by omega) hkd hc hbestv
              · rw [ite_eq_right hcmp] at h
                simp only [Option.some.injEq] at h
                subst h
                by_cases hcase : k = start
                · subst k
                  exact le_rfl
                · exact (le_of_not_gt hcmp).trans
                    (ihle k (by omega) hkd hc hbestv)
            · rw [dite_eq_right hbest0] at h
              simp only [Option.some.injEq] at h
              subst h
              by_cases hcase : k = start
              · subst k
                exact le_rfl
              · exfalso
                exact hbest0 hbestv
          · rw [dite_eq_right hc0] at h
            contradiction
    · contradiction

/-- The smallest child is no greater than every valid child of `i`. -/
private theorem darySmallestChild_le {α : Type u} [LinearOrder α]
    (a : Array α) (d i c : Nat) (hd : 2 ≤ d)
    (h : darySmallestChild a d i = some c)
    (j : Nat) (hj : j < a.size) (hjpos : 0 < j) (hp : daryParent d j = i) :
    a[c]'(darySmallestChild_valid a d i c h) ≤ a[j]'(by
      exact hj) := by
  obtain ⟨k, hkd, rfl⟩ := daryChild_of_parent hd hjpos hp
  exact darySmallestChildFrom_le h k (Nat.zero_le k) hkd hj
    (darySmallestChild_valid a d i c h)

/-- **$d$-ary sift-down.** Let $\alpha$ be a linearly ordered type, let $a$ be an array over
$\alpha$, and let $i$ and $d$ be natural numbers with $d \ge 2$. Sifting down from $i$ in $a$
returns $a$ if $i$ has no valid $d$-ary child in $a$. Otherwise let $c$ be the smallest valid
$d$-ary child of $i$, with ties broken toward the lowest child offset: if $a_c < a_i$, swap the
entries at $i$ and $c$ and sift down from $c$ in the resulting array; otherwise return $a$. -/
def darySiftDown {α : Type u} [LinearOrder α]
    (a : Array α) (i d : Nat) (hd : 2 ≤ d) : Array α :=
  match hchild : darySmallestChild a d i with
  | none => a
  | some c =>
    have hc : c < a.size := darySmallestChild_valid a d i c hchild
    have hi : i < a.size := (darySmallestChild_gt hd hchild).trans hc
    if hlt : a[c] < a[i] then
      darySiftDown (a.swap i c hi hc) c d hd
    else
      a
termination_by a.size - i
decreasing_by
  simp only [Array.size_swap]
  have := darySmallestChild_gt hd hchild
  omega

/-- **Sifting down in a $d$-ary heap permutes the array.** Let $\alpha$ be a linearly ordered type,
let $a$ be an array over $\alpha$, and let $i$ and $d$ be natural numbers with $d \ge 2$. The
array produced by $d$-ary sifting down from index $i$ in $a$ is a permutation of $a$. -/
theorem darySiftDown_perm {α : Type u} [LinearOrder α]
    (a : Array α) (i d : Nat) (hd : 2 ≤ d) :
    (darySiftDown a i d hd).Perm a := by
  induction hm : a.size - i using Nat.strong_induction_on generalizing a i with
  | ind n ih =>
    rw [darySiftDown]
    split
    · exact Array.Perm.refl _
    · rename_i c hchild
      dsimp only
      split
      · have hc : c < a.size := darySmallestChild_valid a d i c hchild
        have hgt : i < c := darySmallestChild_gt hd hchild
        have hi : i < a.size := hgt.trans hc
        have hdec : (a.swap i c hi hc).size - c < n := by
            simp only [Array.size_swap]
            rw [← hm]
            omega
        exact (ih _ hdec (a.swap i c hi hc) c rfl).trans
          (Array.swap_perm hi hc)
      · exact Array.Perm.refl _

/-- **Sifting down in a $d$-ary heap preserves the multiset of entries.** Let $\alpha$ be a
linearly ordered type, let $a$ be an array over $\alpha$, and let $i$ and $d$ be natural numbers
with $d \ge 2$. The array produced by $d$-ary sifting down from index $i$ in $a$ has the same
multiset of entries as $a$. -/
theorem darySiftDown_multiset {α : Type u} [LinearOrder α]
    (a : Array α) (i d : Nat) (hd : 2 ≤ d) :
    (↑(darySiftDown a i d hd).toList : Multiset α) = (↑a.toList : Multiset α) :=
  Multiset.coe_eq_coe.mpr (darySiftDown_perm a i d hd).toList

private theorem darySiftDownReady_swap {α : Type u} [LinearOrder α]
    (a : Array α) (d i c : Nat) (hchild : darySmallestChild a d i = some c)
    (h : DarySiftDownReady d a i)
    (hlt : a[c]'(darySmallestChild_valid a d i c hchild) < a[i]'h.index_valid) :
    DarySiftDownReady d
      (a.swap i c h.index_valid (darySmallestChild_valid a d i c hchild)) c := by
  have hd : 2 ≤ d := h.arity_valid
  have hc : c < a.size := darySmallestChild_valid a d i c hchild
  have hic : i < c := darySmallestChild_gt hd hchild
  have hpci : daryParent d c = i := darySmallestChild_parent hd hchild
  refine {
    arity_valid := hd
    index_valid := by simpa using hc
    ordered_except := ?_
    parent_below_children := ?_
  }
  · intro j hj hjpos hparentc
    have hja : j < a.size := by simpa using hj
    by_cases hjc : j = c
    · subst j
      simp [hpci, hlt.le]
    · by_cases hji : j = i
      · subst j
        have hipos : 0 < i := hjpos
        have hold := h.parent_below_children c hc (by omega) hpci hipos
        have hparent_ne_c : daryParent d i ≠ c := by
          have := daryParent_lt hd hipos
          omega
        have hparent_ne_i : daryParent d i ≠ i := (daryParent_lt hd hipos).ne
        rw [Array.getElem_swap_of_ne hparent_ne_i hparent_ne_c,
          Array.getElem_swap_left]
        exact hold
      · by_cases hparenti : daryParent d j = i
        · have hold := darySmallestChild_le a d i c hd hchild j hja hjpos hparenti
          simpa only [Array.getElem_swap, hparenti, hji, hjc, hic.ne, ite_true,
            ite_false] using hold
        · have hold := h.ordered_except j hja hjpos hparenti
          have hparent_ne_c : daryParent d j ≠ c := hparentc
          rw [Array.getElem_swap_of_ne hparenti hparent_ne_c,
            Array.getElem_swap_of_ne hji hjc]
          exact hold
  · intro j hj hjpos hparent hcp
    have hja : j < a.size := by simpa using hj
    have hparent' : daryParent d j = c := by simpa using hparent
    have hjc : j ≠ c := by
      intro heq
      subst j
      exact (daryParent_lt hd hcp).ne hparent'
    have hcj : c < j := by
      rw [← hparent']
      exact daryParent_lt hd hjpos
    have hji : j ≠ i := by omega
    have hold := h.ordered_except j hja hjpos (by omega)
    have hold' : a[c]'hc ≤ a[j] := by simpa only [hparent'] using hold
    simpa only [Array.getElem_swap, hpci, hji, hjc, hic.ne, ite_true, ite_false]
      using hold'

private theorem dary_no_child_ordered {α : Type u} [LinearOrder α]
    {d : Nat} {a : Array α} {i : Nat} (h : DarySiftDownReady d a i)
    (hnone : darySmallestChild a d i = none) : DaryHeapOrdered d a := by
  have hchild0 : ¬daryChild d i 0 < a.size := by
    intro hc
    obtain ⟨c, hc'⟩ := darySmallestChildFrom_isSome (a := a) (d := d) (i := i)
      (start := 0) (k := 0) (Nat.zero_le 0) (by have hv := h.arity_valid; omega) hc
    change darySmallestChildFrom a d i 0 = none at hnone
    rw [hc'] at hnone
    contradiction
  refine { arity_valid := h.arity_valid, parent_le := ?_ }
  intro j hj hjpos
  by_cases hp : daryParent d j = i
  · obtain ⟨k, -, rfl⟩ := daryChild_of_parent h.arity_valid hjpos hp
    exact (hchild0 ((by simp only [daryChild]; omega : daryChild d i 0 ≤
      daryChild d i k).trans_lt hj)).elim
  · exact h.ordered_except j hj hjpos hp

private theorem dary_no_swap_ordered {α : Type u} [LinearOrder α]
    {d : Nat} {a : Array α} {i c : Nat} (h : DarySiftDownReady d a i)
    (hchild : darySmallestChild a d i = some c)
    (hnlt : ¬a[c]'(darySmallestChild_valid a d i c hchild) < a[i]'h.index_valid) :
    DaryHeapOrdered d a := by
  refine { arity_valid := h.arity_valid, parent_le := ?_ }
  intro j hj hjpos
  by_cases hp : daryParent d j = i
  · have hbase :=
      (le_of_not_gt hnlt).trans
        (darySmallestChild_le a d i c h.arity_valid hchild j hj hjpos hp)
    simpa only [hp] using hbase
  · exact h.ordered_except j hj hjpos hp

/-- **Sifting down restores $d$-ary heap order.** Let $\alpha$ be a linearly ordered type, let
$d \ge 2$, and let $a$ be an array over $\alpha$ that is ready for $d$-ary sifting down at an
index $i$. Then the array produced by $d$-ary sifting down from index $i$ in $a$ is $d$-ary heap
ordered. -/
theorem darySiftDown_ordered {α : Type u} [LinearOrder α]
    (d : Nat) (a : Array α) (i : Nat) (hd : 2 ≤ d)
    (h : DarySiftDownReady d a i) :
    DaryHeapOrdered d (darySiftDown a i d hd) := by
  induction hm : a.size - i using Nat.strong_induction_on generalizing a i with
  | ind n ih =>
    rw [darySiftDown]
    split
    · rename_i hchild
      exact dary_no_child_ordered h hchild
    · rename_i c hchild
      dsimp only
      split
      · have hlt' : a[c]'(darySmallestChild_valid a d i c hchild) <
            a[i]'h.index_valid := by
          assumption
        have hready := darySiftDownReady_swap a d i c hchild h hlt'
        have hdec : (a.swap i c h.index_valid
            (darySmallestChild_valid a d i c hchild)).size - c < n := by
          simp only [Array.size_swap]
          rw [← hm]
          have := darySmallestChild_gt hd hchild
          have := darySmallestChild_valid a d i c hchild
          have := h.index_valid
          omega
        exact ih _ hdec _ _ hready rfl
      · have hnlt' :
            ¬a[c]'(darySmallestChild_valid a d i c hchild) < a[i]'h.index_valid := by
          assumption
        exact dary_no_swap_ordered h hchild hnlt'

/-- **Last-to-root move on an array.** For a nonempty array $a = (a_0, \dots, a_{n-1})$, the
last-to-root move swaps $a_0$ and $a_{n-1}$ and then deletes the last entry, producing an array
$b = (b_0, \dots, b_{n-2})$ of length $n - 1$: when $n \ge 2$, $b_0 = a_{n-1}$ and
$b_i = a_i$ for $0 < i < n - 1$, and $b$ is empty when $n = 1$. -/
def daryMoveLastToRoot {α : Type u} (a : Array α) (hne : 0 < a.size) :
    Array α :=
  (a.swap 0 (a.size - 1) hne (by omega)).pop

/-- **Last-to-root move in a $d$-ary heap is ready for sift-down.** Let $d$ be a natural number,
let $a$ be a $d$-ary heap ordered array with at least two entries over a linearly ordered type,
and let $b = (b_0, \dots, b_{m-1})$ be the array obtained from $a$ by the last-to-root move.
Then $b$ is ready for a $d$-ary sift-down at index $0$: $d \ge 2$, $0 < m$, and
$b_{\lfloor (j-1)/d \rfloor} \le b_j$ for every index $j$ with $0 < j < m$ whose parent index
$\lfloor (j-1)/d \rfloor$ is not $0$. -/
theorem daryMoveLastToRoot_siftDownReady {α : Type u} [LinearOrder α]
    (d : Nat) (a : Array α) (h : DaryHeapOrdered d a) (htwo : 1 < a.size) :
    DarySiftDownReady d (daryMoveLastToRoot a (by omega)) 0 := by
  let last := a.size - 1
  have hzero : 0 < a.size := by omega
  have hlast : last < a.size := by omega
  refine {
    arity_valid := h.arity_valid
    index_valid := by simp [daryMoveLastToRoot]; omega
    ordered_except := ?_
    parent_below_children := ?_
  }
  · intro j hj hjpos hpzero
    have hjlt : j < a.size - 1 := by
      simpa [daryMoveLastToRoot] using hj
    have hja : j < a.size := by omega
    have hjlast : j ≠ last := by omega
    have hparentlast : daryParent d j ≠ last := by
      have := daryParent_lt h.arity_valid hjpos
      omega
    have hold := h.parent_le j hja hjpos
    simpa only [daryMoveLastToRoot, Array.getElem_pop, Array.getElem_swap, last,
      hpzero, hjlast, hparentlast, ne_of_gt hjpos, ite_false] using hold
  · intro _ _ _ _ hzero'
    omega

private theorem daryMoveLastToRoot_cons_perm {α : Type u}
    (a : Array α) (hne : 0 < a.size) :
    (a[0]'hne :: (daryMoveLastToRoot a hne).toList).Perm a.toList := by
  let last := a.size - 1
  let b := a.swap 0 last hne (by omega)
  have hbne : b.toList ≠ [] := by
    intro heq
    have hbpos : 0 < b.toList.length := by simpa [b] using hne
    rw [heq] at hbpos
    simp at hbpos
  have hlast : b.toList.getLast hbne = a[0]'hne := by
    rw [List.getLast_eq_getElem]
    simp [b, last]
  have hdecomp := List.dropLast_append_getLast hbne
  rw [hlast] at hdecomp
  have hperm : (a[0]'hne :: b.toList.dropLast).Perm b.toList := by
    exact List.perm_append_comm.trans (List.Perm.of_eq hdecomp)
  have hswap := (Array.swap_perm hne (by omega : a.size - 1 < a.size)).toList
  simpa [daryMoveLastToRoot, b, Array.toList_pop] using hperm.trans hswap

/-- **Last-to-root move in a $d$-ary heap removes one copy of the root.** For every nonempty
array $a = (a_0, \dots, a_{n-1})$ over a linearly ordered type, the multiset of entries of the
array obtained from $a$ by the last-to-root move equals the multiset of entries of $a$ with one
occurrence of $a_0$ removed. -/
theorem daryMoveLastToRoot_elements {α : Type u} [LinearOrder α]
    (a : Array α) (hne : 0 < a.size) :
    (↑(daryMoveLastToRoot a hne).toList : Multiset α) =
      (↑a.toList : Multiset α).erase (a[0]'hne) := by
  have hp := daryMoveLastToRoot_cons_perm a hne
  have hm : a[0]'hne ::ₘ (↑(daryMoveLastToRoot a hne).toList : Multiset α) =
      (↑a.toList : Multiset α) := Multiset.coe_eq_coe.mpr hp
  rw [← hm, Multiset.erase_cons_head]

/-- **$d$-ary min-heap.** A $d$-ary min-heap over a linearly ordered type $\alpha$ consists of a
natural number $d \ge 2$, its arity, and an array $a = (a_0, \dots, a_{n-1})$ of elements of
$\alpha$, stored in level order, that is $d$-ary heap ordered:
$a_{\lfloor (i-1)/d \rfloor} \le a_i$ for every index $i$ with $0 < i < n$. -/
structure DaryMinHeap (α : Type u) [LinearOrder α] where
  /-- The normalized arity, always at least two. -/
  arity : Nat
  arity_valid : 2 ≤ arity
  /-- The level-order storage array. -/
  data : Array α
  ordered : DaryHeapOrdered arity data

/-- **Elements of a d-ary heap.** The multiset of elements of a $d$-ary min-heap $h$ over a
linearly ordered type is the multiset of the entries of its level-order storage array, counted
with multiplicity. -/
def DaryMinHeap.elements {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) : Multiset α := h.data.toList

/-- **Empty d-ary heap.** For a natural number $r$ (the requested arity), the empty heap is the
$d$-ary min-heap over a linearly ordered type with arity $d = \max(2, r)$ and an empty storage
array; a requested arity below two is thus normalized to two. -/
def DaryMinHeap.empty {α : Type u} [LinearOrder α]
    (requestedArity : Nat) : DaryMinHeap α where
  arity := normalizedArity requestedArity
  arity_valid := normalizedArity_valid requestedArity
  data := #[]
  ordered := {
    arity_valid := normalizedArity_valid requestedArity
    parent_le := by simp
  }

/-- **Insertion into a $d$-ary heap.** Inserting a value $x$ into a $d$-ary min-heap $h$ of arity
$d$ gives the heap of the same arity $d$ whose array is obtained by appending $x$ at the end of
the level-order array of $h$ and sifting it up from that last index: while the current index
$i > 0$ holds an entry strictly smaller than the entry at its parent index
$\lfloor (i-1)/d \rfloor$, the two entries are swapped and the process continues from the
parent. Only the ancestor path of the new entry is changed. -/
def DaryMinHeap.push {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) (x : α) : DaryMinHeap α where
  arity := h.arity
  arity_valid := h.arity_valid
  data := darySiftUp (h.data.push x) h.data.size h.arity h.arity_valid
  ordered := darySiftUp_ordered h.arity _ _
    (daryPush_siftUpReady h.arity h.arity_valid h.data h.ordered x)

/-- **Minimum query on a $d$-ary min-heap.** The minimum query on a $d$-ary min-heap $h$
returns the entry at index $0$ (the root) of the storage array of $h$, or nothing if the array
is empty. -/
def DaryMinHeap.min? {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) : Option α := h.data[0]?

/-- **The minimum query on a $d$-ary heap fails exactly when it is empty.** For a $d$-ary
min-heap $h$, the minimum query on $h$ (which returns the entry at index $0$ of the storage
array, if any) returns nothing if and only if the storage array of $h$ is empty. -/
theorem DaryMinHeap.min?_eq_none_iff {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) : h.min? = none ↔ h.data.size = 0 := by
  simp [DaryMinHeap.min?, getElem?_def]

/-- **The minimum query on a $d$-ary heap returns an element of the heap.** Let $h$ be a
$d$-ary min-heap. If the minimum query on $h$ returns $x$, then $x$ belongs to the multiset of
elements of $h$. -/
theorem DaryMinHeap.min?_mem {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x : α} (hx : h.min? = some x) : x ∈ h.elements := by
  unfold DaryMinHeap.min? at hx
  simp only [getElem?_def] at hx
  split at hx
  · simp only [Option.some.injEq] at hx
    subst x
    simp [DaryMinHeap.elements, Array.mem_toList_iff]
  · contradiction

/-- **The minimum query on a $d$-ary heap returns a least element.** Let $h$ be a $d$-ary
min-heap. If the minimum query on $h$ returns $x$, then $x \le y$ for every element $y$ of the
multiset of elements of $h$. -/
theorem DaryMinHeap.min?_le {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x y : α} (hx : h.min? = some x) (hy : y ∈ h.elements) :
    x ≤ y := by
  unfold DaryMinHeap.min? at hx
  simp only [getElem?_def] at hx
  split at hx
  · simp only [Option.some.injEq] at hx
    subst x
    change y ∈ h.data.toList at hy
    rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
    simpa using h.ordered.root_le h.arity_valid i (by simpa using hi)
  · contradiction

/-- **Insertion into a d-ary heap adds one occurrence.** For a $d$-ary min-heap $h$ over a
linearly ordered type and a value $x$, the multiset of elements of the heap obtained by inserting
$x$ into $h$ is the multiset of elements of $h$ with one more occurrence of $x$. -/
theorem DaryMinHeap.elements_push {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) (x : α) :
    (h.push x).elements = x ::ₘ h.elements := by
  have hp := (darySiftUp_perm (h.data.push x) h.data.size h.arity h.arity_valid).toList
  rw [Array.toList_push] at hp
  apply Multiset.coe_eq_coe.mpr
  exact hp.trans List.perm_append_comm

/-- **Insertion keeps a $d$-ary heap ordered.** Let $h$ be a $d$-ary min-heap of arity $d$ and let
$x$ be a value. Then the level-order array of the heap obtained by inserting $x$ into $h$ is
$d$-ary heap-ordered for the same arity $d$. -/
theorem DaryMinHeap.push_ordered {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) (x : α) :
    DaryHeapOrdered h.arity (h.push x).data :=
  (h.push x).ordered

/-- **Insertion into a $d$-ary heap raises the multiplicity by one.** For every $d$-ary min-heap
$h$ over a linearly ordered type and every value $x$, the multiplicity of $x$ among the elements
of the heap obtained by inserting $x$ into $h$ is one more than its multiplicity among the
elements of $h$. -/
theorem DaryMinHeap.count_push_self {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) (x : α) :
    Multiset.count x (h.push x).elements = Multiset.count x h.elements + 1 := by
  rw [h.elements_push x]
  simp

/-- **Insertion into a $d$-ary heap preserves other multiplicities.** For every $d$-ary min-heap
$h$ over a linearly ordered type and all values $x \ne y$, the multiplicity of $y$ among the
elements of the heap obtained by inserting $x$ into $h$ equals the multiplicity of $y$ among the
elements of $h$. -/
theorem DaryMinHeap.count_push_of_ne {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) {x y : α} (hyx : y ≠ x) :
    Multiset.count y (h.push x).elements = Multiset.count y h.elements := by
  rw [h.elements_push x]
  simp [hyx]

/-- **Removing the root of a $d$-ary min-heap.** Let $h$ be a $d$-ary min-heap whose storage
array $a$ is nonempty. Removing the root of $h$ gives the heap of arity $d$ whose storage array
is empty if $a$ has one entry. Otherwise the last entry of $a$ replaces the root, the last
position is dropped, and the new root is repeatedly swapped with its smallest $d$-ary child
while that child is smaller. -/
def DaryMinHeap.extractTail {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) (hne : 0 < h.data.size) : DaryMinHeap α :=
  if hone : h.data.size = 1 then
    ⟨h.arity, h.arity_valid, #[], {
      arity_valid := h.arity_valid
      parent_le := by simp
    }⟩
  else
    have htwo : 1 < h.data.size := by omega
    let moved := daryMoveLastToRoot h.data hne
    ⟨h.arity, h.arity_valid, darySiftDown moved 0 h.arity h.arity_valid,
      darySiftDown_ordered h.arity moved 0 h.arity_valid
        (daryMoveLastToRoot_siftDownReady h.arity h.data h.ordered htwo)⟩

/-- **Removing the root of a $d$-ary heap preserves its arity.** For a $d$-ary min-heap $h$
with nonempty storage array, the heap obtained from $h$ by removing its root has the same
arity $d$ as $h$. -/
theorem DaryMinHeap.extractTail_arity {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) (hne : 0 < h.data.size) :
    (h.extractTail hne).arity = h.arity := by
  unfold DaryMinHeap.extractTail
  split <;> rfl

private theorem DaryMinHeap.extractTail_elements {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) (hne : 0 < h.data.size) :
    (h.extractTail hne).elements = h.elements.erase (h.data[0]'hne) := by
  unfold DaryMinHeap.extractTail
  split
  · have hlist : h.data.toList = [h.data[0]'hne] := by
      apply List.ext_get
      · simp
        omega
      · intro i hi₁ hi₂
        have hi : i = 0 := by
          simp at hi₂
          omega
        subst i
        simp [Array.getElem_toList]
    change ((#[] : Array α).toList : Multiset α) =
      (↑h.data.toList : Multiset α).erase (h.data[0]'hne)
    rw [hlist]
    simp
  · have hp := (darySiftDown_perm (daryMoveLastToRoot h.data hne) 0
      h.arity h.arity_valid).toList
    have hm :
        (↑(darySiftDown (daryMoveLastToRoot h.data hne) 0 h.arity
          h.arity_valid).toList : Multiset α) =
        (↑(daryMoveLastToRoot h.data hne).toList : Multiset α) :=
      Multiset.coe_eq_coe.mpr hp
    change (↑(darySiftDown (daryMoveLastToRoot h.data hne) 0 h.arity
        h.arity_valid).toList : Multiset α) =
      (↑h.data.toList : Multiset α).erase (h.data[0]'hne)
    exact hm.trans (daryMoveLastToRoot_elements h.data hne)

private theorem DaryMinHeap.extractTail_cons_elements {α : Type u}
    [LinearOrder α] (h : DaryMinHeap α) (hne : 0 < h.data.size) :
    h.data[0]'hne ::ₘ (h.extractTail hne).elements = h.elements := by
  unfold DaryMinHeap.extractTail
  split
  · have hlist : h.data.toList = [h.data[0]'hne] := by
      apply List.ext_get
      · simp
        omega
      · intro i hi₁ hi₂
        have hi : i = 0 := by
          simp at hi₂
          omega
        subst i
        simp [Array.getElem_toList]
    change h.data[0]'hne ::ₘ ((#[] : Array α).toList : Multiset α) =
      (h.data.toList : Multiset α)
    rw [hlist]
    rfl
  · have hsift := (darySiftDown_perm (daryMoveLastToRoot h.data hne) 0
      h.arity h.arity_valid).toList
    have hmove := daryMoveLastToRoot_cons_perm h.data hne
    apply Multiset.coe_eq_coe.mpr
    exact (List.Perm.cons _ hsift).trans hmove

/-- **Building a $d$-ary min-heap from a list.** Let $\alpha$ be a linearly ordered type, let
$r \in \mathbb{N}$ be a requested arity, and let $d = \max(2, r)$. The min-heap built from the
empty list is the empty min-heap of arity $d$, and the min-heap built from a list with head $x$
and tail $xs$ of elements of $\alpha$ is obtained by inserting $x$ into the min-heap built from
$xs$. Thus the min-heap built from $[x_1, \dots, x_n]$ starts from the empty min-heap of arity
$d$ and inserts $x_n$, then $x_{n-1}$, and so on, ending with $x_1$, each by $d$-ary
insertion. -/
def DaryMinHeap.ofList {α : Type u} [LinearOrder α]
    (requestedArity : Nat) : List α → DaryMinHeap α
  | [] => DaryMinHeap.empty requestedArity
  | x :: xs => (DaryMinHeap.ofList requestedArity xs).push x

/-- **Building a heap from a list keeps its elements.** For every requested arity $r$ and every
list $xs$ over a linearly ordered type, the multiset of elements of the min-heap of arity
$\max(2, r)$ built from $xs$ by successive insertions equals the multiset of entries of $xs$. -/
theorem DaryMinHeap.elements_ofList {α : Type u} [LinearOrder α]
    (requestedArity : Nat) (xs : List α) :
    (DaryMinHeap.ofList requestedArity xs).elements = (↑xs : Multiset α) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [DaryMinHeap.ofList, DaryMinHeap.elements_push, ih]
    rfl

/-- **Arity of a $d$-ary heap built from a list.** For every requested arity $r \in \mathbb{N}$
and every list $xs$ over a linearly ordered type, the $d$-ary min-heap built from $xs$ with
requested arity $r$ has arity equal to the normalized arity of $r$, namely $\max(2, r)$. -/
theorem DaryMinHeap.arity_ofList {α : Type u} [LinearOrder α]
    (requestedArity : Nat) (xs : List α) :
    (DaryMinHeap.ofList requestedArity xs).arity = normalizedArity requestedArity := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [DaryMinHeap.ofList, DaryMinHeap.push] using ih

/-- **Extracting the minimum of a $d$-ary min-heap.** For a $d$-ary min-heap $h$,
extracting the minimum returns nothing if the storage array of $h$ is empty. Otherwise it
returns the root entry (the entry at index $0$) together with the heap obtained from $h$ by
removing its root: the last entry moves to the root and sifts down along a single $d$-ary
child path. -/
def DaryMinHeap.extractMin {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) : Option (α × DaryMinHeap α) :=
  if hne : 0 < h.data.size then
    some (h.data[0]'hne, h.extractTail hne)
  else
    none

/-- **Extracting the minimum of a d-ary heap fails exactly on the empty heap.** For a $d$-ary
min-heap $h$ over a linearly ordered type, extracting the minimum from $h$ returns no result if
and only if the storage array of $h$ is empty. -/
theorem DaryMinHeap.extractMin_eq_none_iff {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) : h.extractMin = none ↔ h.data.size = 0 := by
  simp [DaryMinHeap.extractMin]

/-- **Extracted minimum and remaining d-ary heap recover the original elements.** Let $h$ be a
$d$-ary min-heap over a linearly ordered type. If extracting the minimum from $h$ succeeds,
returning a value $x$ and a heap $h'$, then the multiset of elements of $h$ is the multiset of
elements of $h'$ with one more occurrence of $x$. -/
theorem DaryMinHeap.extractMin_cons_elements {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x : α} {rest : DaryMinHeap α}
    (hx : h.extractMin = some (x, rest)) :
    x ::ₘ rest.elements = h.elements := by
  unfold DaryMinHeap.extractMin at hx
  split at hx
  · simp only [Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    exact h.extractTail_cons_elements _
  · contradiction

/-- **Extracting the minimum of a d-ary heap removes one occurrence.** Let $h$ be a $d$-ary
min-heap over a linearly ordered type. If extracting the minimum from $h$ succeeds, returning a
value $x$ and a heap $h'$, then the multiset of elements of $h'$ is obtained from the multiset of
elements of $h$ by removing one occurrence of $x$. -/
theorem DaryMinHeap.extractMin_elements {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x : α} {rest : DaryMinHeap α}
    (hx : h.extractMin = some (x, rest)) :
    rest.elements = h.elements.erase x := by
  rw [← h.extractMin_cons_elements hx, Multiset.erase_cons_head]

/-- **Extracting the minimum of a d-ary heap lowers its multiplicity by one.** Let $h$ be a
$d$-ary min-heap over a linearly ordered type. If extracting the minimum from $h$ succeeds,
returning a value $x$ and a heap $h'$, then the multiplicity of $x$ in the multiset of elements
of $h'$ is its multiplicity in the multiset of elements of $h$ minus one. -/
theorem DaryMinHeap.extractMin_count {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x : α} {rest : DaryMinHeap α}
    (hx : h.extractMin = some (x, rest)) :
    Multiset.count x rest.elements = Multiset.count x h.elements - 1 := by
  have hc := congrArg (Multiset.count x) (h.extractMin_cons_elements hx)
  simp only [Multiset.count_cons] at hc
  simp at hc
  omega

/-- **The extracted minimum of a d-ary heap is one of its elements.** Let $h$ be a $d$-ary
min-heap over a linearly ordered type. If extracting the minimum from $h$ succeeds, returning a
value $x$ and a heap $h'$, then $x$ belongs to the multiset of elements of $h$. -/
theorem DaryMinHeap.extractMin_mem {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x : α} {rest : DaryMinHeap α}
    (hx : h.extractMin = some (x, rest)) : x ∈ h.elements := by
  rw [← h.extractMin_cons_elements hx]
  simp

/-- **The extracted minimum of a d-ary heap is a lower bound.** Let $h$ be a $d$-ary min-heap
over a linearly ordered type. If extracting the minimum from $h$ succeeds, returning a value $x$
and a heap $h'$, then $x \le y$ for every element $y$ of the multiset of elements of $h$. -/
theorem DaryMinHeap.extractMin_le {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x y : α} {rest : DaryMinHeap α}
    (hx : h.extractMin = some (x, rest)) (hy : y ∈ h.elements) : x ≤ y := by
  unfold DaryMinHeap.extractMin at hx
  split at hx
  · simp only [Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    change y ∈ h.data.toList at hy
    rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
    simpa using h.ordered.root_le h.arity_valid i (by simpa using hi)
  · contradiction

/-- **Extracting the minimum preserves the arity of a d-ary heap.** Let $h$ be a $d$-ary min-heap
over a linearly ordered type. If extracting the minimum from $h$ succeeds, returning a value $x$
and a heap $h'$, then $h'$ has the same arity as $h$. -/
theorem DaryMinHeap.extractMin_arity {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x : α} {rest : DaryMinHeap α}
    (hx : h.extractMin = some (x, rest)) : rest.arity = h.arity := by
  unfold DaryMinHeap.extractMin at hx
  split at hx
  · simp only [Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩
    exact h.extractTail_arity _
  · contradiction

/-- **Extracting the minimum leaves a heap-ordered $d$-ary heap.** Let $h$ be a $d$-ary
min-heap. If extracting the minimum of $h$ returns a value $x$ and a heap $h'$ of arity $d'$,
then $d' \ge 2$ and the storage array $a$ of $h'$ is heap-ordered: for every index $i$ with
$0 < i < |a|$, the entry $a_{\lfloor (i-1)/d' \rfloor}$ is at most $a_i$. -/
theorem DaryMinHeap.extractMin_ordered {α : Type u} [LinearOrder α]
    {h : DaryMinHeap α} {x : α} {rest : DaryMinHeap α}
    (_hx : h.extractMin = some (x, rest)) :
    DaryHeapOrdered rest.arity rest.data :=
  rest.ordered

/-- **Size of a $d$-ary min-heap.** For every $d$-ary min-heap $h$ over a linearly ordered type,
the number of elements of $h$, counted with multiplicity, equals the length of its backing
array. -/
theorem DaryMinHeap.card_elements {α : Type u} [LinearOrder α]
    (h : DaryMinHeap α) : h.elements.card = h.data.size := by
  simp [DaryMinHeap.elements]

/-! ### Bridge to the binary heap at arity two -/

/-- The binary parent map is the `d`-ary parent map at arity two. -/
theorem heapParent_eq_daryParent_two (i : Nat) : heapParent i = daryParent 2 i :=
  rfl

/-- The binary left child is the arity-two child with offset zero. -/
theorem heapLeft_eq_daryChild_two (i : Nat) : heapLeft i = daryChild 2 i 0 :=
  rfl

/-- The binary right child is the arity-two child with offset one. -/
theorem heapRight_eq_daryChild_two (i : Nat) : heapRight i = daryChild 2 i 1 :=
  rfl

/-- The binary heap-order invariant is the `d`-ary invariant at arity two. -/
theorem heapOrdered_iff_daryHeapOrdered_two {α : Type u} [LE α] (a : Array α) :
    HeapOrdered a ↔ DaryHeapOrdered 2 a :=
  ⟨fun h => ⟨le_rfl, fun i hi hpos => h i hi hpos⟩,
    fun h i hi hpos => h.parent_le i hi hpos⟩

/-- **Sift Up eq dary Sift Up two.**
For keys in a linearly ordered type, binary sift-up equals $d$-ary sift-up at arity two on every
array and every start index, without a heap-validity or in-bounds hypothesis. -/
theorem siftUp_eq_darySiftUp_two {α : Type u} [LinearOrder α] (a : Array α) (i : Nat) :
    siftUp a i = darySiftUp a i 2 le_rfl := by
  induction i using Nat.strong_induction_on generalizing a with
  | _ i ih =>
    rw [siftUp, darySiftUp]
    split
    · split
      · rename_i hi hpos
        have hp : heapParent i < i := by unfold heapParent; omega
        simp only [show daryParent 2 i = heapParent i from rfl]
        split
        · exact ih _ hp _
        · rfl
      · rfl
    · rfl

/-- **Smaller Child eq dary Smallest Child two.**
For keys in a linearly ordered type, the binary smaller-child selector equals the $d$-ary
smallest-child selector at arity two on every array and index, without a heap-validity or in-bounds
hypothesis; both prefer the earlier child on ties. -/
theorem smallerChild_eq_darySmallestChild_two {α : Type u} [LinearOrder α] (a : Array α) (i : Nat) :
    smallerChild a i = darySmallestChild a 2 i := by
  unfold darySmallestChild
  rw [darySmallestChildFrom, darySmallestChildFrom, darySmallestChildFrom]
  simp only [smallerChild, daryChild, heapLeft, heapRight]
  by_cases hl : 2 * i + 1 < a.size <;> by_cases hr : 2 * i + 2 < a.size <;>
    simp [hl, hr, show 2 * i + 1 + 1 = 2 * i + 2 by omega]
  rfl

/-- **Sift Down eq dary Sift Down two.**
For keys in a linearly ordered type, binary sift-down equals $d$-ary sift-down at arity two on every
array and every start index, without a heap-validity or in-bounds hypothesis. -/
theorem siftDown_eq_darySiftDown_two {α : Type u} [LinearOrder α] (a : Array α) (i : Nat) :
    siftDown a i = darySiftDown a i 2 le_rfl := by
  induction hn : a.size - i using Nat.strong_induction_on generalizing a i with
  | _ n ih =>
    have hsc := smallerChild_eq_darySmallestChild_two a i
    rw [siftDown, darySiftDown]
    split
    · split
      · rfl
      · simp_all
    · split
      · simp_all
      · rename_i c h1 c' h2
        rw [h1, h2] at hsc
        cases hsc
        have hc : c < a.size := smallerChild_valid a i c h1
        have hgt : i < c := smallerChild_gt a i c h1
        dsimp only
        by_cases hlt : a[c] < a[i]
        · simp only [hlt, ↓reduceDIte]
          exact ih (a.size - c) (by omega) _ _ (by simp only [Array.size_swap])
        · simp only [hlt, ↓reduceDIte]

/-- View a binary min-heap as an arity-two heap with the same storage array. -/
def MinHeap.toDary {α : Type u} [LinearOrder α] (h : MinHeap α) : DaryMinHeap α where
  arity := 2
  arity_valid := le_rfl
  data := h.data
  ordered := (heapOrdered_iff_daryHeapOrdered_two h.data).mp h.ordered

/-- The arity-two view of a binary heap has arity two. -/
@[simp]
theorem MinHeap.toDary_arity {α : Type u} [LinearOrder α] (h : MinHeap α) :
    h.toDary.arity = 2 :=
  rfl

/-- The arity-two view of a binary heap keeps its storage array. -/
@[simp]
theorem MinHeap.toDary_data {α : Type u} [LinearOrder α] (h : MinHeap α) :
    h.toDary.data = h.data :=
  rfl

/-- The arity-two view of a binary heap represents the same multiset. -/
@[simp]
theorem MinHeap.toDary_elements {α : Type u} [LinearOrder α] (h : MinHeap α) :
    h.toDary.elements = h.elements :=
  rfl

/-- The empty binary heap is the empty arity-two heap. -/
theorem MinHeap.toDary_empty {α : Type u} [LinearOrder α] :
    (MinHeap.empty : MinHeap α).toDary = DaryMinHeap.empty 2 :=
  rfl

/-- Binary insertion agrees with arity-two insertion. -/
theorem MinHeap.toDary_push {α : Type u} [LinearOrder α] (h : MinHeap α) (x : α) :
    (h.push x).toDary = h.toDary.push x := by
  simp only [MinHeap.toDary, MinHeap.push, DaryMinHeap.push, siftUp_eq_darySiftUp_two]

/-- **To Dary extract Min.**
For a binary min-heap over a linearly ordered type, extracting the minimum agrees with extracting it
from the arity-two view of the heap: both return nothing when the heap is empty, and otherwise both
return the same key, with the remaining arity-two heap equal to the arity-two view of the remaining
binary heap. -/
theorem MinHeap.toDary_extractMin {α : Type u} [LinearOrder α] (h : MinHeap α) :
    h.extractMin.map (fun p => (p.1, p.2.toDary)) = h.toDary.extractMin := by
  unfold MinHeap.extractMin DaryMinHeap.extractMin
  by_cases hne : 0 < h.data.size
  · simp only [MinHeap.toDary_data, hne, ↓reduceDIte, Option.map_some]
    unfold MinHeap.extractTail DaryMinHeap.extractTail
    by_cases hone : h.data.size = 1
    · simp only [MinHeap.toDary_data, hone, ↓reduceDIte]
      rfl
    · simp only [MinHeap.toDary_data, hone, ↓reduceDIte]
      simp only [MinHeap.toDary, siftDown_eq_darySiftDown_two, moveLastToRoot,
        daryMoveLastToRoot]
  · simp [hne]

/-- View an arity-two heap as a binary min-heap with the same storage array. -/
def DaryMinHeap.toBinary {α : Type u} [LinearOrder α] (h : DaryMinHeap α)
    (h2 : h.arity = 2) : MinHeap α where
  data := h.data
  ordered := (heapOrdered_iff_daryHeapOrdered_two h.data).mpr (h2 ▸ h.ordered)

/-- Viewing a binary heap at arity two and back returns the original heap. -/
@[simp]
theorem MinHeap.toDary_toBinary {α : Type u} [LinearOrder α] (h : MinHeap α) :
    h.toDary.toBinary h.toDary_arity = h :=
  rfl

/-- Viewing an arity-two heap as a binary heap and back returns the original heap. -/
theorem DaryMinHeap.toBinary_toDary {α : Type u} [LinearOrder α] (h : DaryMinHeap α)
    (h2 : h.arity = 2) : (h.toBinary h2).toDary = h := by
  cases h
  cases h2
  rfl

end Cslib.Algorithms.Lean
