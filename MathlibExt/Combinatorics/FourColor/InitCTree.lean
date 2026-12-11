/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/initctree.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CTree
public import MathlibExt.Combinatorics.FourColor.Dyck

/-!
# The initial colour tree

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`initctree.v`).

The initial (full) colour tree for ring size `h` stores every even partial trace of length `h`
whose completion avoids `c0`, with multiplicity the number of matching chromograms. It is built
by dynamic programming: first a table of its leaves, then tables of subtrees of height
`1, 2, …, h - 2`; the `i`-th pair of a table holds the two subtrees that can occur after a trace in
which `c2` and `c3` occur `i` times in total, the first one after traces with an even colour sum
and the second after an odd one. Odd traces are pruned when the final tree of height `h - 1` is
assembled from three subtrees of height `h - 2`.

## Main definitions

* `MetaMathlibExt.FourColor.ctreeInitTree h`: the initial colour tree for ring size `h`.
* `MetaMathlibExt.FourColor.CtreeTable`, `MetaMathlibExt.FourColor.ctreeTableSub`,
  `MetaMathlibExt.FourColor.ctreeLeafTable`, `MetaMathlibExt.FourColor.ctreeMergeTable`,
  `MetaMathlibExt.FourColor.ctreePrune1` … `MetaMathlibExt.FourColor.ctreePrune3`.

## Main statements

* `MetaMathlibExt.FourColor.ctree_init_tree_proper`: the initial tree is proper of height `h`.
* `MetaMathlibExt.FourColor.ctree_sub_init_tree`: its multiplicities are the Dyck numbers
  `dyck (countCbit1 (ctrace et))` of the even traces `et` of length `h` with `c0 ∉ ctrace et`.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `iteri` (mathcomp) | `iteri` |
| `ctree_table`, `ctree_table_sub` | `CtreeTable`, `ctreeTableSub` |
| `ctree_add_dyck`, `ctree_leaf_table_from` | `ctreeAddDyck`, `ctreeLeafTableFrom` |
| `ctree_leaf_table`, `ctree_merge_pair` | `ctreeLeafTable`, `ctreeMergePair` |
| `ctree_merge_table`, `ctree_prune_1` … `_3` | `ctreeMergeTable`, `ctreePrune1` … `3` |
| `ctree_init_tree` | `ctreeInitTree` |
| each lemma `X` | the theorem `X` (same name) |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

/-- mathcomp's `iteri`: `iteri 0 f x = x` and `iteri (n + 1) f x = f n (iteri n f x)`, that is
`f (n - 1) (… (f 1 (f 0 x)))`. -/
def iteri {α : Type*} : ℕ → (ℕ → α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => f n (iteri n f x)

/-- **Colour tree tables** (Gonthier's `ctree_table`): lists of colour tree pairs. -/
abbrev CtreeTable := List CtreePair

/-- **Table entries** (Gonthier's `ctree_table_sub`): `ctreeTableSub tab i b` is component `b` of
the `i`-th pair of `tab` (of `ctreeEmptyPair` when `i` is out of range): the subtree occurring
after a trace in which `c2` and `c3` occur `i` times and whose colour sum has lower bit `b`. -/
def ctreeTableSub (tab : CtreeTable) (i : ℕ) (b : Bool) : Ctree :=
  ctreePairSub (tab.getD i ctreeEmptyPair) b

/-- **Adding Dyck multiplicities** (Gonthier's `ctree_add_dyck`): `ctreeAddDyck m 0 = leaf` and
`ctreeAddDyck m (n + 1) = iteri (m + 1) (fun m' => ctreeAddDyck (m' + 1) n)`; it adds
`genDyck (m + 1) (m + 2 n)` leaves on top of its argument. -/
def ctreeAddDyck : ℕ → ℕ → Ctree → Ctree
  | _, 0 => .leaf
  | m, n + 1 => iteri (m + 1) (fun m' => ctreeAddDyck (m' + 1) n)

/-- **Leaf tables** (Gonthier's `ctree_leaf_table_from`): `ctreeLeafTableFrom lf n h` is the list
of `h` pairs `⟨lf, lf⟩, ⟨empty, lf⟩, ⟨lf', lf'⟩, ⟨empty, lf'⟩, …` with
`lf' = ctreeAddDyck 2 n lf`, the leaf counter `n` increasing by one every two pairs. -/
def ctreeLeafTableFrom : Ctree → ℕ → ℕ → CtreeTable
  | _, _, 0 => []
  | lf, _, 1 => [⟨lf, lf⟩]
  | lf, n, h + 2 => ⟨lf, lf⟩ :: ⟨.empty, lf⟩ :: ctreeLeafTableFrom (ctreeAddDyck 2 n lf) (n + 1) h

/-- **The leaf table** (Gonthier's `ctree_leaf_table`):
`⟨empty, leaf empty⟩ :: ctreeLeafTableFrom (leaf empty) 0 h`, the table of the nonempty leaves of
the initial tree for ring size `h`. -/
def ctreeLeafTable (h : ℕ) : CtreeTable :=
  ⟨.empty, .leaf .empty⟩ :: ctreeLeafTableFrom (.leaf .empty) 0 h

/-- **Merging pairs** (Gonthier's `ctree_merge_pair`):
`ctreeMergePair ⟨t₀, t₁⟩ ⟨t₂, t₃⟩ = ⟨ctreeCons t₁ t₂ t₃, ctreeCons t₀ t₃ t₂⟩`. -/
def ctreeMergePair : CtreePair → CtreePair → CtreePair
  | ⟨t₀, t₁⟩, ⟨t₂, t₃⟩ => ⟨ctreeCons t₁ t₂ t₃, ctreeCons t₀ t₃ t₂⟩

/-- **Merging tables** (Gonthier's `ctree_merge_table`): the table of subtrees one level higher,
`ctreeMergeTable (p :: tab) = pairmap ctreeMergePair p tab` (merging consecutive pairs) and
`ctreeMergeTable [] = []`. -/
def ctreeMergeTable : CtreeTable → CtreeTable
  | line :: tab => pairmap ctreeMergePair line tab
  | [] => []

/-- **Pruning** (Gonthier's `ctree_prune_1`): removes the branches of a tree in which `c3` occurs
before `c2`: `node t₁ t₂ t₃ ↦ ctreeCons (ctreePrune1 t₁) t₂ empty`. -/
def ctreePrune1 : Ctree → Ctree
  | .node t₁ t₂ _ => ctreeCons (ctreePrune1 t₁) t₂ .empty
  | t => t

/-- **Pruning** (Gonthier's `ctree_prune_2`): removes the branches of a tree in which `c1` occurs
before `c3`: `node t₁ t₂ t₃ ↦ ctreeCons empty (ctreePrune2 t₂) t₃`. -/
def ctreePrune2 : Ctree → Ctree
  | .node _ t₂ t₃ => ctreeCons .empty (ctreePrune2 t₂) t₃
  | t => t

/-- **Pruning** (Gonthier's `ctree_prune_3`): removes the branches of a tree in which `c2` occurs
before `c1`: `node t₁ t₂ t₃ ↦ ctreeCons t₁ empty (ctreePrune3 t₃)`. -/
def ctreePrune3 : Ctree → Ctree
  | .node t₁ _ t₃ => ctreeCons t₁ .empty (ctreePrune3 t₃)
  | t => t

/-- **The initial colour tree** (Gonthier's `ctree_init_tree`): merge the leaf table `h - 1`
times; if the result starts with `⟨t₀, t₁⟩, ⟨t₂, t₃⟩`, the tree is
`ctreeCons (ctreePrune1 t₁) (ctreePrune2 t₂) (ctreePrune3 t₃)`, and `empty` otherwise. -/
def ctreeInitTree (h : ℕ) : Ctree :=
  match ctreeMergeTable^[h - 1] (ctreeLeafTable h) with
  | ⟨_, t₁⟩ :: ⟨t₂, t₃⟩ :: _ => ctreeCons (ctreePrune1 t₁) (ctreePrune2 t₂) (ctreePrune3 t₃)
  | _ => .empty

/-! ### Leaf correctness -/

theorem ctree_add_dyck_leaf_of (m n d : ℕ) :
    ctreeAddDyck m n (ctreeLeafOf d) = ctreeLeafOf (genDyck (m + 1) (m + 2 * n) + d) := by
  induction n generalizing m d with
  | zero =>
    simp only [ctreeAddDyck, Nat.mul_zero, Nat.add_zero, genDyck_all_close]
    rw [Nat.add_comm]; rfl
  | succ n ih =>
    simp only [ctreeAddDyck]
    induction m generalizing d with
    | zero =>
      change ctreeAddDyck 1 n (ctreeLeafOf d) = _
      rw [ih]
      congr 2
      rw [show 0 + 2 * (n + 1) = (2 * n + 1) + 1 by omega, genDyck_succ_succ, genDyck_zero_succ,
        show 1 + 2 * n = 2 * n + 1 by omega]
      rfl
    | succ m ihm =>
      rw [iteri, ihm, ih]
      have key : genDyck (m + 1 + 1) (m + 1 + 2 * (n + 1)) =
          genDyck (m + 3) (m + 2 * n + 2) + genDyck (m + 1) (m + 2 * n + 2) := by
        rw [show m + 1 + 2 * (n + 1) = (m + 2 * n + 2) + 1 by omega]; rfl
      rw [key, show m + 1 + 1 + 2 * n = m + 2 * n + 2 by omega,
        show m + 2 * (n + 1) = m + 2 * n + 2 by omega, show m + 1 + 1 + 1 = m + 3 by omega]
      congr 1
      omega

private theorem length_ctreeLeafTableFrom : ∀ (lf : Ctree) (n h : ℕ),
    (ctreeLeafTableFrom lf n h).length = h
  | _, _, 0 => rfl
  | _, _, 1 => rfl
  | lf, n, h + 2 => by
    simp [ctreeLeafTableFrom, length_ctreeLeafTableFrom _ _ h]

theorem ctree_leaf_table_size (h : ℕ) : (ctreeLeafTable h).length = h + 1 := by
  simp [ctreeLeafTable, length_ctreeLeafTableFrom]

/-- The contents of the leaf table at index `i` and parity `b₀`. -/
private def leafEntry (i : ℕ) (b₀ : Bool) : Ctree :=
  if c0 ∈ [ccons (i % 2 == 1) b₀] then .empty
  else ctreeLeafOf (dyck (i + countCbit1 [ccons (i % 2 == 1) b₀]))

private theorem leafEntry_odd (i : ℕ) (b : Bool) (hi : i % 2 = 1) :
    leafEntry i b = ctreeLeafOf (dyck (i + 1)) := by
  have : (i % 2 == 1) = true := by simp [hi]
  cases b <;> simp [leafEntry, this, ccons, countCbit1, cbit1]

private theorem leafEntry_even (i : ℕ) (b : Bool) (hi : i % 2 = 0) :
    leafEntry i b = if b then ctreeLeafOf (dyck i) else .empty := by
  have : (i % 2 == 1) = false := by simp [hi]
  cases b <;> simp [leafEntry, this, ccons, countCbit1, cbit1]

private theorem leafTableFrom_sub : ∀ (h n j : ℕ) (b : Bool), j < h →
    ctreeTableSub (ctreeLeafTableFrom (ctreeLeafOf (dyck (2 * n + 2))) n h) j b =
      leafEntry (j + 2 * n + 1) b
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | 1, n, 0, b, _ => by
    rw [leafEntry_odd _ _ (by omega), show 0 + 2 * n + 1 + 1 = 2 * n + 2 by omega]
    cases b <;> rfl
  | 1, _, _ + 1, _, hj => absurd hj (by omega)
  | h + 2, n, 0, b, _ => by
    rw [leafEntry_odd _ _ (by omega), show 0 + 2 * n + 1 + 1 = 2 * n + 2 by omega]
    cases b <;> rfl
  | h + 2, n, 1, b, _ => by
    rw [leafEntry_even _ _ (by omega), show 1 + 2 * n + 1 = 2 * n + 2 by omega]
    cases b <;> rfl
  | h + 2, n, j + 2, b, hj => by
    have hd : ctreeAddDyck 2 n (ctreeLeafOf (dyck (2 * n + 2))) =
        ctreeLeafOf (dyck (2 * (n + 1) + 2)) := by
      have h1 : dyck (2 * (n + 1) + 2) = genDyck 3 (2 * n + 2) + genDyck 1 (2 * n + 2) := by
        simp only [dyck]
        rw [show 2 * (n + 1) + 2 = (2 * n + 3) + 1 by omega, genDyck_succ_succ, genDyck_zero_succ,
          Nat.add_zero, show 2 * n + 3 = (2 * n + 2) + 1 by omega, genDyck_succ_succ]
      rw [ctree_add_dyck_leaf_of, h1, show 2 + 2 * n = 2 * n + 2 by omega]
      rfl
    have := leafTableFrom_sub h (n + 1) j b (by omega)
    simp only [ctreeLeafTableFrom, hd]
    simp only [ctreeTableSub, List.getD_cons_succ] at this ⊢
    rw [this]
    congr 1
    omega

theorem ctree_leaf_table_sub (h i : ℕ) (b₀ : Bool) (hi : i ≤ h) :
    ctreeTableSub (ctreeLeafTable h) i b₀ =
      if c0 ∈ [ccons (i % 2 == 1) b₀] then .empty
      else ctreeLeafOf (dyck (i + countCbit1 [ccons (i % 2 == 1) b₀])) := by
  rcases i with _ | j
  · cases b₀
    · simp [ctreeLeafTable, ctreeTableSub, ctreePairSub, ccons]
    · rfl
  · change _ = leafEntry (j + 1) b₀
    have := leafTableFrom_sub h 0 j b₀ (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at this
    have h1 : ctreeLeafOf (dyck 2) = .leaf .empty := rfl
    rw [h1] at this
    simp only [ctreeLeafTable, ctreeTableSub, List.getD_cons_succ] at this ⊢
    rw [this]

/-! ### Global correctness -/

/-- The multiplicity of `et` in the entry `(i, b₀)` of a table of subtrees of height `k`. -/
private def entryCount (i : ℕ) (b₀ : Bool) (k : ℕ) (et : Colseq) : ℕ :=
  if et.length = k ∧ c0 ∉ et ++ [ccons (i % 2 == 1) b₀ + sumt et] then
    dyck (i + countCbit1 (et ++ [ccons (i % 2 == 1) b₀ + sumt et]))
  else 0

private theorem mod_two_succ (i : ℕ) : ((i + 1) % 2 == 1) = !(i % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, Nat.add_mod]

private theorem countCbit1_cons (c : Color) (l : Colseq) :
    countCbit1 (c :: l) = (cbit1 c).toNat + countCbit1 l := rfl

private theorem entryCount_nil (i : ℕ) (b₀ : Bool) (k : ℕ) :
    entryCount i b₀ (k + 1) [] = 0 := by
  simp [entryCount]

private theorem entryCount_c0 (i : ℕ) (b₀ : Bool) (k : ℕ) (et : Colseq) :
    entryCount i b₀ (k + 1) (c0 :: et) = 0 := by
  simp [entryCount, -c0_eq_zero]

private theorem entryCount_c1 (i : ℕ) (b₀ : Bool) (k : ℕ) (et : Colseq) :
    entryCount i b₀ (k + 1) (c1 :: et) = entryCount i (!b₀) k et := by
  have hc : ∀ p b, ccons p b + c1 = ccons p (!b) := by decide
  simp only [entryCount, List.length_cons, Nat.add_right_cancel_iff, List.cons_append,
    List.mem_cons, sumt_cons, ← add_assoc, hc, countCbit1_cons]
  simp [cbit1, -c0_eq_zero]

private theorem entryCount_c2 (i : ℕ) (b₀ : Bool) (k : ℕ) (et : Colseq) :
    entryCount i b₀ (k + 1) (c2 :: et) = entryCount (i + 1) b₀ k et := by
  have hc : ∀ p b, ccons p b + c2 = ccons (!p) b := by decide
  simp only [entryCount, List.length_cons, Nat.add_right_cancel_iff, List.cons_append,
    List.mem_cons, sumt_cons, ← add_assoc, hc, countCbit1_cons, mod_two_succ]
  simp [cbit1, -c0_eq_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem entryCount_c3 (i : ℕ) (b₀ : Bool) (k : ℕ) (et : Colseq) :
    entryCount i b₀ (k + 1) (c3 :: et) = entryCount (i + 1) (!b₀) k et := by
  have hc : ∀ p b, ccons p b + c3 = ccons (!p) (!b) := by decide
  simp only [entryCount, List.length_cons, Nat.add_right_cancel_iff, List.cons_append,
    List.mem_cons, sumt_cons, ← add_assoc, hc, countCbit1_cons, mod_two_succ]
  simp [cbit1, -c0_eq_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem getD_pairmap {α β : Type*} (f : α → α → β) (x : α) (l : List α) (i : ℕ)
    (hi : i < l.length) (d : β) (d' : α) :
    (pairmap f x l).getD i d = f ((x :: l).getD i d') (l.getD i d') := by
  induction l generalizing x i with
  | nil => simp at hi
  | cons y l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [pairmap, List.getD_cons_succ]
      exact ih y i (by simpa using hi)

private theorem ctreePairSub_mergePair (p q : CtreePair) (b : Bool) :
    ctreePairSub (ctreeMergePair p q) b =
      ctreeCons (ctreePairSub p (!b)) (ctreePairSub q b) (ctreePairSub q (!b)) := by
  obtain ⟨_, _⟩ := p; obtain ⟨_, _⟩ := q; cases b <;> rfl

private theorem length_ctreeMergeTable (tab : CtreeTable) :
    (ctreeMergeTable tab).length = tab.length - 1 := by
  cases tab with
  | nil => rfl
  | cons line tab => simp [ctreeMergeTable, length_pairmap]

private theorem ctreeTableSub_merge (tab : CtreeTable) (i : ℕ) (hi : i + 1 < tab.length)
    (b : Bool) :
    ctreeTableSub (ctreeMergeTable tab) i b =
      ctreeCons (ctreeTableSub tab i (!b)) (ctreeTableSub tab (i + 1) b)
        (ctreeTableSub tab (i + 1) (!b)) := by
  cases tab with
  | nil => simp at hi
  | cons line tab =>
    simp only [ctreeTableSub, ctreeMergeTable]
    rw [getD_pairmap _ _ _ _ (by simpa using hi) _ ctreeEmptyPair, ctreePairSub_mergePair]
    rfl

/-- The table invariant of the dynamic programming construction. -/
private theorem table_inv (h k : ℕ) (hk : k ≤ h) :
    (ctreeMergeTable^[k] (ctreeLeafTable h)).length = h + 1 - k ∧
      ∀ i < h + 1 - k, ∀ b,
        ctreeProper k (ctreeTableSub (ctreeMergeTable^[k] (ctreeLeafTable h)) i b) ∧
        ∀ et, ctreeSub (ctreeTableSub (ctreeMergeTable^[k] (ctreeLeafTable h)) i b) et =
          entryCount i b k et := by
  induction k with
  | zero =>
    refine ⟨ctree_leaf_table_size h, fun i hi b => ?_⟩
    simp only [Function.iterate_zero, id_eq]
    rw [ctree_leaf_table_sub h i b (by omega)]
    refine ⟨?_, fun et => ?_⟩
    · split
      · trivial
      · exact ctree_leaf_of_proper _
    · rcases et with _ | ⟨e, et⟩
      · simp only [entryCount, List.length_nil, List.nil_append, sumt_nil, add_zero, true_and]
        split <;> simp [ctree_sub_leaf_of]
      · simp only [entryCount, List.length_cons, Nat.add_one_ne_zero, false_and, ite_false]
        split <;> simp [ctree_sub_leaf_of]
  | succ k ih =>
    obtain ⟨hlen, hinv⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [length_ctreeMergeTable, hlen]; omega, fun i hi b => ?_⟩
    rw [ctreeTableSub_merge _ _ (by omega)]
    obtain ⟨p₁, s₁⟩ := hinv i (by omega) (!b)
    obtain ⟨p₂, s₂⟩ := hinv (i + 1) (by omega) b
    obtain ⟨p₃, s₃⟩ := hinv (i + 1) (by omega) (!b)
    refine ⟨ctree_cons_proper p₁ p₂ p₃, fun et => ?_⟩
    rw [ctree_sub_cons]
    rcases et with _ | ⟨e, et⟩
    · rw [entryCount_nil]; rfl
    · cases e with
      | c0 => rw [entryCount_c0]; rfl
      | c1 => rw [ctreeSub_node_c1, s₁, entryCount_c1]
      | c2 => rw [ctreeSub_node_c2, s₂, entryCount_c2]
      | c3 => rw [ctreeSub_node_c3, s₃, entryCount_c3]

private theorem ctree_sub_prune_1 (t : Ctree) (et : Colseq) :
    ctreeSub (ctreePrune1 t) et = if evenTail et then ctreeSub t et else 0 := by
  induction et generalizing t with
  | nil => cases t <;> simp [ctreePrune1, ctree_sub_cons, evenTail]
  | cons e et ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      simp only [ctreePrune1, ctree_sub_cons]
      cases e
      · rw [ctreeSub_node_c0', ctreeSub_node_c0']; exact (ite_self _).symm
      · rw [ctreeSub_node_c1, ctreeSub_node_c1, ih]; rfl
      · rw [ctreeSub_node_c2, ctreeSub_node_c2]; rfl
      · rw [ctreeSub_node_c3, ctreeSub_empty]; rfl
    | leaf => simp [ctreePrune1]
    | empty => simp [ctreePrune1]

private theorem ctree_sub_prune_2 (t : Ctree) (et : Colseq) :
    ctreeSub (ctreePrune2 t) et = if evenTail (permt e312 et) then ctreeSub t et else 0 := by
  induction et generalizing t with
  | nil => cases t <;> simp [ctreePrune2, ctree_sub_cons, evenTail]
  | cons e et ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      simp only [ctreePrune2, ctree_sub_cons, permt_cons]
      cases e
      · rw [ctreeSub_node_c0', ctreeSub_node_c0']; exact (ite_self _).symm
      · rw [ctreeSub_node_c1, ctreeSub_empty]; rfl
      · rw [ctreeSub_node_c2, ctreeSub_node_c2, ih]; rfl
      · rw [ctreeSub_node_c3, ctreeSub_node_c3]; rfl
    | leaf => exact (ite_self _).symm
    | empty => simp [ctreePrune2]

private theorem ctree_sub_prune_3 (t : Ctree) (et : Colseq) :
    ctreeSub (ctreePrune3 t) et = if evenTail (permt e231 et) then ctreeSub t et else 0 := by
  induction et generalizing t with
  | nil => cases t <;> simp [ctreePrune3, ctree_sub_cons, evenTail]
  | cons e et ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      simp only [ctreePrune3, ctree_sub_cons, permt_cons]
      cases e
      · rw [ctreeSub_node_c0', ctreeSub_node_c0']; exact (ite_self _).symm
      · rw [ctreeSub_node_c1, ctreeSub_node_c1]; rfl
      · rw [ctreeSub_node_c2, ctreeSub_empty]; rfl
      · rw [ctreeSub_node_c3, ctreeSub_node_c3, ih]; rfl
    | leaf => exact (ite_self _).symm
    | empty => simp [ctreePrune3]

private theorem prune1_proper : ∀ h t, ctreeProper h t → ctreeProper h (ctreePrune1 t) := by
  intro h
  induction h with
  | zero =>
    intro t ht
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf => exact ht
    | empty => trivial
  | succ h ih =>
    intro t ht
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, h₂, -⟩ := ht
      exact ctree_cons_proper (ih _ h₁) h₂ trivial
    | leaf => simp [ctreeProper] at ht
    | empty => trivial

private theorem prune2_proper : ∀ h t, ctreeProper h t → ctreeProper h (ctreePrune2 t) := by
  intro h
  induction h with
  | zero =>
    intro t ht
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf => exact ht
    | empty => trivial
  | succ h ih =>
    intro t ht
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, -, h₂, h₃⟩ := ht
      exact ctree_cons_proper trivial (ih _ h₂) h₃
    | leaf => simp [ctreeProper] at ht
    | empty => trivial

private theorem prune3_proper : ∀ h t, ctreeProper h t → ctreeProper h (ctreePrune3 t) := by
  intro h
  induction h with
  | zero =>
    intro t ht
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf => exact ht
    | empty => trivial
  | succ h ih =>
    intro t ht
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, -, h₃⟩ := ht
      exact ctree_cons_proper h₁ trivial (ih _ h₃)
    | leaf => simp [ctreeProper] at ht
    | empty => trivial

/-- The last table of the construction has exactly two entries. -/
private theorem last_table (h : ℕ) :
    ∃ t₀ t₁ t₂ t₃, ctreeMergeTable^[h] (ctreeLeafTable (h + 1)) = [⟨t₀, t₁⟩, ⟨t₂, t₃⟩] := by
  obtain ⟨hlen, -⟩ := table_inv (h + 1) h (by omega)
  have hlen' : (ctreeMergeTable^[h] (ctreeLeafTable (h + 1))).length = 2 := by omega
  generalize ctreeMergeTable^[h] (ctreeLeafTable (h + 1)) = T at hlen' ⊢
  match T, hlen' with
  | [⟨t₀, t₁⟩, ⟨t₂, t₃⟩], _ => exact ⟨t₀, t₁, t₂, t₃, rfl⟩

theorem ctreeInitTree_zero : ctreeInitTree 0 = .empty := rfl

theorem ctree_init_tree_proper (h : ℕ) : ctreeProper h (ctreeInitTree h) := by
  rcases h with _ | h
  · rw [ctreeInitTree_zero]; trivial
  · obtain ⟨t₀, t₁, t₂, t₃, hT⟩ := last_table h
    obtain ⟨-, hinv⟩ := table_inv (h + 1) h (by omega)
    have e₁ := (hinv 0 (by omega) true).1
    have e₂ := (hinv 1 (by omega) false).1
    have e₃ := (hinv 1 (by omega) true).1
    rw [hT] at e₁ e₂ e₃
    simp only [ctreeInitTree, Nat.add_sub_cancel, hT]
    exact ctree_cons_proper (prune1_proper _ _ e₁) (prune2_proper _ _ e₂) (prune3_proper _ _ e₃)

theorem ctree_sub_init_tree (h : ℕ) (et : Colseq) :
    ctreeSub (ctreeInitTree h) et =
      if et.length = h ∧ c0 ∉ ctrace et ∧ evenTrace et = true then
        dyck (countCbit1 (ctrace et))
      else 0 := by
  rcases h with _ | h
  · rw [ctreeInitTree_zero, ctreeSub_empty]
    rcases et with _ | ⟨e, et⟩
    · simp [ctrace]
    · simp
  · obtain ⟨t₀, t₁, t₂, t₃, hT⟩ := last_table h
    obtain ⟨-, hinv⟩ := table_inv (h + 1) h (by omega)
    have e₁ := (hinv 0 (by omega) true).2
    have e₂ := (hinv 1 (by omega) false).2
    have e₃ := (hinv 1 (by omega) true).2
    rw [hT] at e₁ e₂ e₃
    simp only [ctreeTableSub, List.getD_cons_succ, List.getD_cons_zero, ctreePairSub] at e₁ e₂ e₃
    simp only [ctreeInitTree, Nat.add_sub_cancel, hT, ctree_sub_cons]
    rcases et with _ | ⟨e, et⟩
    · simp
    · cases e with
      | c0 => rw [ctreeSub_node_c0']; simp [ctrace]
      | c1 =>
        rw [ctreeSub_node_c1, ctree_sub_prune_1, e₁]
        simp only [entryCount, evenTrace, ttail, properTrace, headColor, ctrace, edgeRot]
        simp [sumt_cons, countCbit1_cons, cbit1, ccons, -c0_eq_zero]
        split_ifs <;> simp_all
      | c2 =>
        rw [ctreeSub_node_c2, ctree_sub_prune_2, e₂]
        simp only [entryCount, evenTrace, ttail, properTrace, headColor, ctrace, edgeRot]
        simp [sumt_cons, countCbit1_cons, cbit1, ccons, -c0_eq_zero, Nat.add_comm 1]
        split_ifs <;> simp_all
      | c3 =>
        rw [ctreeSub_node_c3, ctree_sub_prune_3, e₃]
        simp only [entryCount, evenTrace, ttail, properTrace, headColor, ctrace, edgeRot]
        simp [sumt_cons, countCbit1_cons, cbit1, ccons, -c0_eq_zero, Nat.add_comm 1]
        split_ifs <;> simp_all

end MetaMathlibExt.FourColor
