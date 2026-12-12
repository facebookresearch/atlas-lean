/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.GridStages

/-!
# The items stage on raw bit lists

The first stage of the grid-matrix emitter reads a dense CNF formula and writes the items of the
grid matrix (`GridRule.items`). This module defines the total function `itemsMap` on all bit
lists that the items machine computes, and proves that on the dense encoding of a formula whose
clauses all have `V` slots it gives `itemsBits` of the grid items.

The raw input is read as a list of bit pairs (`pairsOf`, a dangling last bit is paired with
`false`). The pair `00` ends a clause; the others are slots. The number of clauses `m`, the
number `V` of slots before the first `00`, and the number of pairs `1·` (literal slots) are
`pstats`. The slot of cell `(r, s)` with `r, s ≥ 1` is read from pair `(r - 1) (V + 1) + (s - 1)`
(`rawCode`); pairs past the end read as `00`, an empty slot.

## Main results

* `Grid.itemsMap`: the total function.
* `Grid.itemsMap_encodeCNF`: on the dense encoding of a nonempty formula whose clauses all have
  `V` slots, `itemsMap` is `itemsBits` of the grid items with `k = 2 X + V + 1`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Cslib.Complexity.DenseSAT

/-! ### Reading a raw bit list -/

/-- **Bit pairs of a bit list.** The consecutive pairs of bits of the list, in order; a
dangling last bit `a` gives the pair `(a, false)`. -/
def pairsOf : List Bool → List (Bool × Bool)
  | [] => []
  | [a] => [(a, false)]
  | a :: b :: r => (a, b) :: pairsOf r

/-- **Slot code of a bit pair:** `0` when its first bit is `false`, `1` for `(true, false)`
and `2` for `(true, true)`. -/
def pairCode (p : Bool × Bool) : ℕ := if p.1 then (if p.2 then 2 else 1) else 0

/-- **Statistics of a list of bit pairs.** The triple of the number of pairs `(false, false)`;
when the flag `f` is `true`, the number of other pairs before the first `(false, false)` (all
other pairs if there is none), and $0$ when `f` is `false`; and the number of pairs whose first
bit is `true`. -/
def pstats : Bool → List (Bool × Bool) → ℕ × ℕ × ℕ
  | _, [] => (0, 0, 0)
  | f, p :: ps =>
    if p = (false, false) then
      ((pstats false ps).1 + 1, (pstats false ps).2.1, (pstats false ps).2.2)
    else
      ((pstats f ps).1, (pstats f ps).2.1 + (if f then 1 else 0),
        (pstats f ps).2.2 + (if p.1 then 1 else 0))

/-- **Slot code of cell `(r, s)` read from a raw bit list** `x` with `V` slots per clause: $0$
when $r = 0$ or $s = 0$, and otherwise the slot code `pairCode` of the pair at index
$(r - 1)(V + 1) + (s - 1)$ of `pairsOf x`, a missing pair counting as `(false, false)`. -/
def rawCode (x : List Bool) (V r s : ℕ) : ℕ :=
  if r = 0 ∨ s = 0 then 0
  else pairCode ((pairsOf x).getD ((r - 1) * (V + 1) + (s - 1)) (false, false))

/-! ### The grid items, cell by cell -/

namespace GridRule

variable (g : GridRule)

/-- **The items of one cell** with slot code `p`, row flags `fr` and column flags `fs`, at row
`r` and column `s`: first the item `(descCode p fr fs a (bflags k 0), r, s, 0)` for each
$a < B_0$, then, for each $\ell < B_1$ and within it each $j < k$, the item
`(descCode p fr fs (B₀ + ℓ) (bflags k j), r, s, j)`. -/
def cellItems (k p fr fs r s : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range g.B₀).map (fun a => (g.descCode p fr fs a (bflags k 0), r, s, 0)) ++
    (List.range g.B₁).flatMap fun ℓ =>
      (List.range k).map fun j => (g.descCode p fr fs (g.B₀ + ℓ) (bflags k j), r, s, j)

/-- **The items of the grid, cell by cell.** The concatenation, over the rows $r \le m$ and
within each row the columns $s \le V$, of the cell items
`cellItems k (code r s) (bflags (m + 1) r) (bflags (V + 1) s) r s`. -/
def gridItems (m V k : ℕ) (code : ℕ → ℕ → ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (m + 1)).flatMap fun r => (List.range (V + 1)).flatMap fun s =>
    g.cellItems k (code r s) (bflags (m + 1) r) (bflags (V + 1) s) r s

theorem gridItems_congr {m V k : ℕ} {c c' : ℕ → ℕ → ℕ}
    (h : ∀ r ≤ m, ∀ s ≤ V, c r s = c' r s) : g.gridItems m V k c = g.gridItems m V k c' := by
  unfold gridItems
  refine List.flatMap_congr fun r hr => List.flatMap_congr fun s hs => ?_
  rw [List.mem_range] at hr hs
  rw [h r (by omega) s (by omega)]

end GridRule

/-- **Items from statistics.** For a triple `(m, V, X)`, the bit encoding `itemsBits` of the
grid items `gridItems m V k (rawCode x V)` with $k = 2X + V + 1$. -/
def itemsOfStats (g : GridRule) (x : List Bool) (t : ℕ × ℕ × ℕ) : List Bool :=
  itemsBits (g.gridItems t.1 t.2.1 (2 * t.2.2 + t.2.1 + 1) (rawCode x t.2.1))

/-- **The items map.** For a bit list $x$ with `pstats true (pairsOf x) = (m, V, X)`, the bit
encoding `itemsBits` of the grid items `gridItems m V k (rawCode x V)` with
$k = 2X + V + 1$. -/
def itemsMap (g : GridRule) (x : List Bool) : List Bool :=
  itemsOfStats g x (pstats true (pairsOf x))

/-! ### Correctness on dense encodings -/

/-- **Bit pair of a slot:** `(false, true)` for the empty slot `none` and `(true, !b)` for the
literal slot `some b`. -/
def slotPair : Option Bool → Bool × Bool
  | none => (false, true)
  | some b => (true, !b)

theorem pairCode_slotPair (o : Option Bool) : pairCode (slotPair o) = slotCode o := by
  rcases o with _ | _ | _ <;> rfl

theorem slotPair_ne (o : Option Bool) : slotPair o ≠ (false, false) := by
  rcases o with _ | _ | _ <;> simp [slotPair]

theorem pairsOf_encodeClause_append (c : Clause) (rest : List Bool) :
    pairsOf (encodeClause c ++ rest) = c.map slotPair ++ (false, false) :: pairsOf rest := by
  induction c with
  | nil => rfl
  | cons o c ih =>
    have h : encodeClause (o :: c) ++ rest = (encodeSlot o).head! :: (encodeSlot o).getLast! ::
        (encodeClause c ++ rest) := by
      rcases o with _ | _ | _ <;> simp [encodeClause, encodeSlot]
    rw [h, pairsOf, ih]
    rcases o with _ | _ | _ <;> rfl

theorem pairsOf_encodeCNF (φ : CNF) :
    pairsOf (encodeCNF φ) = φ.flatMap fun c => c.map slotPair ++ [(false, false)] := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [encodeCNF, List.flatMap_cons, ← encodeCNF, pairsOf_encodeClause_append, ih]
    simp

theorem pstats_slots (f : Bool) (c : Clause) (rest : List (Bool × Bool)) :
    pstats f (c.map slotPair ++ rest) = ((pstats f rest).1,
      (pstats f rest).2.1 + (if f then c.length else 0),
      (pstats f rest).2.2 + c.countP Option.isSome) := by
  induction c with
  | nil => simp
  | cons o c ih =>
    rw [List.map_cons, List.cons_append, pstats]
    simp only [slotPair_ne o, ↓reduceIte]
    rw [ih]
    rcases o with _ | _ | _ <;> cases f <;> simp [slotPair] <;> omega

theorem numLits_cons (c : Clause) (φ : CNF) :
    numLits (c :: φ) = c.countP Option.isSome + numLits φ := by
  simp [numLits]

theorem pstats_false_encodeCNF (φ : CNF) :
    pstats false (pairsOf (encodeCNF φ)) = (φ.length, 0, numLits φ) := by
  rw [pairsOf_encodeCNF]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [List.flatMap_cons, List.append_assoc, pstats_slots, List.singleton_append, pstats]
    simp only [↓reduceIte]
    rw [ih, numLits_cons]
    simp
    omega

theorem pstats_encodeCNF (c : Clause) (φ : CNF) :
    pstats true (pairsOf (encodeCNF (c :: φ))) = (φ.length + 1, c.length, numLits (c :: φ)) := by
  rw [pairsOf_encodeCNF, List.flatMap_cons, List.append_assoc, pstats_slots,
    List.singleton_append, pstats]
  simp only [↓reduceIte]
  rw [← pairsOf_encodeCNF, pstats_false_encodeCNF, numLits_cons]
  simp
  omega

/-- **Indexing a concatenation of blocks of equal length.** Let `f : α → List β`, `n : ℕ`,
`d : β` and `a₀ : α`, and let `L` be a list such that `f a` has length $n$ for every `a ∈ L`.
Then for all $i < |L|$ and $j < n$, entry $i n + j$ of `L.flatMap f` is entry $j$ of
`f (L.getD i a₀)`, both read with default `d`. -/
theorem getD_flatMap_of_length {α β : Type} (f : α → List β) (n : ℕ) (d : β) (a₀ : α) :
    ∀ (L : List α), (∀ a ∈ L, (f a).length = n) → ∀ i j, i < L.length → j < n →
      (L.flatMap f).getD (i * n + j) d = (f (L.getD i a₀)).getD j d := by
  intro L
  induction L with
  | nil => intro _ i j hi; simp at hi
  | cons a L ih =>
    intro hf i j hi hj
    have ha := hf a (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [zero_mul, zero_add, List.getD_append _ _ _ _ (by omega)]
      rfl
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [ha, Nat.succ_mul]; omega), ha,
        show (i + 1) * n + j - n = i * n + j by rw [Nat.succ_mul]; omega,
        ih (fun b hb => hf b (by simp [hb])) i j (by simpa using hi) hj]
      rfl

theorem rawCode_encodeCNF {φ : CNF} {V : ℕ} (hV : ∀ c ∈ φ, c.length = V) {r s : ℕ}
    (hr : r ≤ φ.length) (hs : s ≤ V) : rawCode (encodeCNF φ) V r s = slotCode (cellSlot φ r s) := by
  unfold rawCode cellSlot
  by_cases h : r = 0 ∨ s = 0
  · simp [h, slotCode]
  · simp only [h, ↓reduceIte]
    rw [pairsOf_encodeCNF]
    have hr' : r - 1 < φ.length := by omega
    have hs' : s - 1 < V + 1 := by omega
    rw [getD_flatMap_of_length _ (V + 1) _ [] φ (fun c hc => by simp [hV c hc]) _ _ hr' hs',
      List.getD_eq_getElem _ _ hr']
    have hc := hV _ (List.getElem_mem hr')
    rw [List.getD_append _ _ _ _ (by simp [hc]; omega),
      List.getD_eq_getElem _ _ (by simp [hc]; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_map, pairCode_slotPair]

/-! ### The grid items cell by cell -/

/-- **Ranges of products.** For natural numbers $a$ and $b$, `List.range (a * b)` is the list
of the numbers $i b + j$ for $i < a$ and, within each $i$, $j < b$, in increasing order. -/
theorem range_mul_eq (a b : ℕ) :
    List.range (a * b) = (List.range a).flatMap fun i => (List.range b).map fun j => i * b + j := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]; simp

namespace GridRule

variable (g : GridRule)

theorem kind_lt {k α : ℕ} (h : α < g.B₀) : (g.kind k α).val = α := by
  simp [kind, h]

theorem ladderIdx_lt {k α : ℕ} (h : α < g.B₀) : g.ladderIdx k α = 0 := by
  simp [ladderIdx, h]

theorem kind_ladder {k ℓ j : ℕ} (hℓ : ℓ < g.B₁) (hj : j < k) :
    (g.kind k (g.B₀ + (ℓ * k + j))).val = g.B₀ + ℓ := by
  have hd : (ℓ * k + j) / k = ℓ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  simp [kind, hd, hℓ]

theorem ladderIdx_ladder {k ℓ j : ℕ} (hj : j < k) : g.ladderIdx k (g.B₀ + (ℓ * k + j)) = j := by
  simp [ladderIdx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_comm (ℓ * k)]

theorem item_eq (φ : CNF) {m V k r s α : ℕ} (hs : s < V + 1) (hα : α < g.blockSize k) :
    g.item φ m V k ((r * (V + 1) + s) * g.blockSize k + α) =
      (g.descCode (slotCode (cellSlot φ r s)) (bflags (m + 1) r) (bflags (V + 1) s)
        (g.kind k α).val (bflags k (g.ladderIdx k α)), r, s, g.ladderIdx k α) := by
  have hB : 0 < g.blockSize k := by omega
  have h1 : ((r * (V + 1) + s) * g.blockSize k + α) % g.blockSize k = α := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hα]
  have h0 : ((r * (V + 1) + s) * g.blockSize k + α) / g.blockSize k = r * (V + 1) + s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hα, zero_add]
  have h2 : (r * (V + 1) + s) / (V + 1) = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
  have h3 : (r * (V + 1) + s) % (V + 1) = s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  simp only [item, h1, h0, h2, h3]

theorem cell_eq (φ : CNF) {m V k r s : ℕ} (hs : s < V + 1) :
    (List.range (g.blockSize k)).map (fun α => g.item φ m V k ((r * (V + 1) + s) *
      g.blockSize k + α)) = g.cellItems k (slotCode (cellSlot φ r s)) (bflags (m + 1) r)
        (bflags (V + 1) s) r s := by
  rw [List.map_congr_left (fun α hα => g.item_eq φ hs (List.mem_range.mp hα))]
  unfold cellItems
  rw [blockSize, List.range_add, range_mul_eq, List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · refine List.map_congr_left fun a ha => ?_
    have ha' := List.mem_range.mp ha
    simp [g.kind_lt ha', g.ladderIdx_lt ha']
  · refine List.flatMap_congr fun ℓ hℓ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hℓ' := List.mem_range.mp hℓ
    have hj' := List.mem_range.mp hj
    simp [g.kind_ladder hℓ' hj', g.ladderIdx_ladder (ℓ := ℓ) hj']

theorem items_eq (φ : CNF) (m V k : ℕ) :
    g.items φ m V k = g.gridItems m V k (fun r s => slotCode (cellSlot φ r s)) := by
  unfold items size gridItems
  rw [range_mul_eq, range_mul_eq, List.flatMap_assoc, List.map_flatMap]
  refine List.flatMap_congr fun r _ => ?_
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun s hs => ?_
  rw [List.map_map]
  exact g.cell_eq φ (List.mem_range.mp hs)

end GridRule

/-- **The items map on dense encodings.** Let $g$ be a grid rule and $\varphi$ a nonempty dense
CNF formula all of whose clauses have $V$ slots. Then `itemsMap g` sends the dense encoding of
$\varphi$ to the bit encoding `itemsBits` of the items `g.items φ m V k` of the grid matrix of
$\varphi$ with $m = |\varphi|$ and ladder length $k = 2X + V + 1$ (`GridRule.ladderLen φ V`),
where $X$ is the number of literal slots of $\varphi$. -/
theorem itemsMap_encodeCNF (g : GridRule) (φ : CNF) (V : ℕ) (hφ : φ ≠ [])
    (hV : ∀ c ∈ φ, c.length = V) :
    itemsMap g (encodeCNF φ) = itemsBits (g.items φ φ.length V (GridRule.ladderLen φ V)) := by
  obtain ⟨c, ψ, rfl⟩ := List.exists_cons_of_ne_nil hφ
  have hc : c.length = V := hV c (by simp)
  rw [itemsMap, pstats_encodeCNF, itemsOfStats, g.items_eq,
    GridRule.ladderLen, List.length_cons]
  dsimp only
  rw [hc]
  congr 1
  exact g.gridItems_congr fun r hr s hs => rawCode_encodeCNF hV (by simpa using hr) hs

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
