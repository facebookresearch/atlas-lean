/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Shalunov's low-degree DAG partition

A directed acyclic graph on $s \ge 1$ vertices with in-degree at most $d \ge 1$ has, for every
integer $b \ge d$, a subdivision (each edge replaced by a directed path through new vertices)
and a partition of the subdivision's vertices into parts of at most $b$ vertices whose
quotient is acyclic, has in-degree at most $2$, and has fewer than $d s / b$ edges on every
directed path. With quotient in-degree at most $d + 1$ instead, every directed path of the
quotient has at most $s / b$ edges.

## Main definitions

* `IsSubdivision G H`: the digraph `H` is a subdivision of the digraph `G`.
* `quotient H P`: the quotient of `H` by a partition `P` of its vertices.
* `HasBoundedPartition G b inDegree depthBound`: `G` has a subdivision and a partition into
  parts of at most `b` vertices whose quotient is acyclic, has in-degree at most `inDegree`,
  and has path lengths satisfying `depthBound`.

## Main results

* `shalunov_dag_partition`: both partitions, for in-degree at most $d$ with $1 \le d \le b$
  and $s \ge 1$.
* `shalunov_dag_partition_wanted`: both partitions, for maximum in-degree $d > 1$ and
  $d \le b \le s$.

## Implementation notes

The construction, derived here, refines the one of the source's Section 3.1. Fix a
topological order of the vertices, and give the $p$-th in-edge of the vertex at position $k$
the slot $d k + p$. With $m$ cables per block ($m = 1$ for quotient in-degree $2$, $m = d$ for
$d + 1$), slots fall into columns of $w = m b$ consecutive slots, split into $m$ cables of $b$
slots each. The vertex at position $k$ lies in the main block of layer
$\lfloor (d k + d - 1) / w \rfloor$, the column of its last slot. An edge whose ends lie in the
main blocks of layers $a < t$ receives one new vertex at each layer strictly between $a$ and
$t$: in the cable of its slot below its slot's column, and, at that column's own layer, in
the column's main block (a relay, for the first vertex of a block whose first slots lie in
the previous column). Every quotient edge then rises by exactly one layer, a main block
receives edges only from the previous main block and the $m$ cables of its column, and a
cable segment only from the segment below it and the main block below it; counting slots
bounds every part by $b$. The source's initial blocks have $\lfloor (d' - 1) b / d \rfloor$
vertices, where $d'$ is the target in-degree; the slot-based block boundaries keep the bound
$d s / b$ when $d$ does not divide $b$.

## References

* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit
  Evaluation*][shalunov2025circuit]
-/

@[expose] public section

namespace MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition

/-- A subdivision replaces each edge by a nonempty directed path. Original vertices are
embedded injectively; path interiors are fresh and disjoint. Every vertex and edge of the
subdivision belongs to the original vertices or these replacement paths. This is a subdivision
predicate for loopless digraphs `G`: if `G` has a loop `u → u`, no `H` satisfies it, not even
`G` itself, since the replacement path of that loop starts and ends at the image of `u` and
must have no repeated vertex. -/
def IsSubdivision {s n : ℕ} (G : Digraph (Fin s)) (H : Digraph (Fin n)) : Prop :=
  ∃ ι : Fin s ↪ Fin n,
    ∃ interior : {e : Fin s × Fin s // G.Adj e.1 e.2} → List (Fin n),
      let path := fun e => ι e.val.1 :: (interior e ++ [ι e.val.2])
      (∀ e, (path e).Nodup ∧ (path e).IsChain H.Adj) ∧
      (∀ e, ∀ v ∈ interior e, ∀ u, v ≠ ι u) ∧
      (∀ e f, e ≠ f → List.Disjoint (interior e) (interior f)) ∧
      (∀ v, (∃ u, v = ι u) ∨ ∃ e, v ∈ interior e) ∧
      ∀ u v, H.Adj u v ↔ ∃ e, (u, v) ∈ (path e).zip (path e).tail

/-- The quotient has one vertex per nonempty part and edges between distinct parts
whenever an original edge crosses between them. Edges within a part are discarded. -/
def quotient {n : ℕ} (H : Digraph (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Digraph {A // A ∈ P.parts} where
  Adj A B := A ≠ B ∧ ∃ u ∈ A.val, ∃ v ∈ B.val, H.Adj u v

/-- A subdivision and partition with bounded part size and quotient in-degree.
The quotient is acyclic; its path lengths count edges, so a vertex list has length
`p.length - 1`. The predicate `depthBound` specifies the numerical bound. -/
def HasBoundedPartition {s : ℕ} (G : Digraph (Fin s)) (b inDegree : ℕ)
    (depthBound : ℕ → Prop) : Prop :=
  ∃ n : ℕ, ∃ H : Digraph (Fin n), IsSubdivision G H ∧
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)),
      (∀ A ∈ P.parts, A.card ≤ b) ∧
      WellFounded (quotient H P).Adj ∧
      (∀ A, ({B | (quotient H P).Adj B A} : Set _).ncard ≤ inDegree) ∧
      ∀ p : List {A // A ∈ P.parts},
        p.IsChain (quotient H P).Adj → p.Nodup → depthBound (p.length - 1)

end MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition

end

namespace MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition

/-! ### Consecutive pairs of a list -/

-- Every list is a chain for the relation "is a consecutive pair of the list".
private theorem isChain_mem_zip_tail {α : Type*} :
    ∀ l : List α, l.IsChain (fun x y => (x, y) ∈ l.zip l.tail)
  | [] => .nil
  | [_] => .singleton _
  | a :: b :: l => .cons_cons (by simp) <|
      (isChain_mem_zip_tail (b :: l)).imp fun x y h => by simp_all

private theorem mem_zip_tail_iff {α : Type*} {l : List α} {x y : α} :
    (x, y) ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, l[i] = x ∧ l[i + 1] = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_zip, List.length_tail] at hi
    simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at h
    exact ⟨i, by omega, h.1, h.2⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, by simp only [List.length_zip, List.length_tail]; omega, ?_⟩
    simp [List.getElem_zip, List.getElem_tail, h1, h2]

/-! ### Topological positions and in-edge indices -/

-- A finite DAG has injective positions below `s` that increase along every edge.
private theorem exists_topological_position {s : ℕ} (G : Digraph (Fin s))
    (hdag : WellFounded G.Adj) :
    ∃ pos : Fin s → ℕ, (∀ v, pos v < s) ∧ Function.Injective pos ∧
      ∀ u v, G.Adj u v → pos u < pos v := by
  classical
  -- `anc v` counts the vertices with a nonempty directed path to `v`.
  let anc : Fin s → ℕ := fun v =>
    (Finset.univ.filter fun u => Relation.TransGen G.Adj u v).card
  have hanc : ∀ u v, G.Adj u v → anc u < anc v := by
    intro u v huv
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2 ⟨u, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.tail huv
    · simpa using Relation.TransGen.single huv
    · simpa using hdag.transGen.irrefl.irrefl u
  let key : Fin s → ℕ ×ₗ Fin s := fun v => toLex (anc v, v)
  have hkey : Function.Injective key := fun u v h => by
    simpa [key] using congrArg (fun p => (ofLex p).2) h
  let pos : Fin s → ℕ := fun v => (Finset.univ.filter fun u => key u < key v).card
  have hmono : ∀ u v, key u < key v → pos u < pos v := by
    intro u v huv
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2 ⟨u, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans huv
    · simpa using huv
    · simp
  refine ⟨pos, fun v => ?_, fun u v h => ?_, fun u v huv => hmono u v ?_⟩
  · calc pos v < (Finset.univ : Finset (Fin s)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, Finset.mem_univ _, lt_irrefl _⟩)
      _ = s := Finset.card_fin s
  · by_contra hne
    rcases lt_or_gt_of_ne (hkey.ne hne) with hlt | hlt
    · exact (hmono u v hlt).ne h
    · exact (hmono v u hlt).ne h.symm
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hanc u v huv))

-- In-edge indices: the in-neighbours of each vertex get distinct indices below `d`.
private theorem exists_inIndex {s d : ℕ} (G : Digraph (Fin s))
    (hdeg : ∀ v, ({u | G.Adj u v} : Set (Fin s)).ncard ≤ d) :
    ∃ idx : Fin s → Fin s → ℕ, (∀ u v, G.Adj u v → idx u v < d) ∧
      ∀ u u' v, G.Adj u v → G.Adj u' v → idx u v = idx u' v → u = u' := by
  classical
  let idx : Fin s → Fin s → ℕ := fun u v =>
    (Finset.univ.filter fun u' => G.Adj u' v ∧ u' < u).card
  have hlt : ∀ u u' v, G.Adj u v → u < u' → idx u v < idx u' v := by
    intro u u' v huv hu
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2 ⟨u, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, hw.2.trans hu⟩
    · simp [huv, hu]
    · simp
  refine ⟨idx, fun u v huv => ?_, fun u u' v hu hu' h => ?_⟩
  · have hcard : (Finset.univ.filter fun u => G.Adj u v).card ≤ d := by
      have h := hdeg v
      rwa [show ({u | G.Adj u v} : Set (Fin s)) = ↑(Finset.univ.filter fun u => G.Adj u v) by
        ext; simp, Set.ncard_coe_finset] at h
    refine lt_of_lt_of_le
      (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2 ⟨u, ?_, ?_⟩)) hcard
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.1
    · simpa using huv
    · simp
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · exact (hlt u u' v hu hlt').ne h
    · exact (hlt u' u v hu' hlt').ne h.symm

/-! ### The construction -/

-- Part labels: `.inl x` is the main block of layer `x`, and `.inr (c, l, j)` is the segment at
-- layer `j` of cable `l` of column `c`.
private abbrev Lab : Type := ℕ ⊕ (ℕ × ℕ × ℕ)

-- The layer of a label.
private def layer : Lab → ℕ
  | .inl x => x
  | .inr (_, _, j) => j

-- The data of the construction: a digraph with topological positions `pos` and in-edge indices
-- `idx`, an in-degree bound `d`, a part size `b` and a number `m` of cables per main block.
private structure Setup (s : ℕ) where
  G : Digraph (Fin s)
  d : ℕ
  b : ℕ
  m : ℕ
  pos : Fin s → ℕ
  idx : Fin s → Fin s → ℕ
  hd : 0 < d
  hb : 0 < b
  hm : 0 < m
  hdw : d ≤ m * b
  pos_lt : ∀ v, pos v < s
  pos_inj : Function.Injective pos
  pos_adj : ∀ u v, G.Adj u v → pos u < pos v
  idx_lt : ∀ u v, G.Adj u v → idx u v < d
  idx_inj : ∀ u u' v, G.Adj u v → G.Adj u' v → idx u v = idx u' v → u = u'

namespace Setup

variable {s : ℕ} (D : Setup s)

-- The edges of `G`.
private abbrev E : Type := {e : Fin s × Fin s // D.G.Adj e.1 e.2}

-- The column width: `m` cables of `b` slots each.
private def w : ℕ := D.m * D.b

-- The main block of a vertex: the column of its last in-edge slot.
private def blk (v : Fin s) : ℕ := (D.d * D.pos v + D.d - 1) / D.w

-- The slot of an edge, its column and its cable within the column.
private def slot (e : D.E) : ℕ := D.d * D.pos e.1.2 + D.idx e.1.1 e.1.2

private def col (e : D.E) : ℕ := D.slot e / D.w

private def sub (e : D.E) : ℕ := D.slot e % D.w / D.b

-- The number of new vertices on an edge: one per layer strictly between its ends' blocks.
private def len (e : D.E) : ℕ := D.blk e.1.2 - D.blk e.1.1 - 1

private theorem w_pos : 0 < D.w := Nat.mul_pos D.hm D.hb

private theorem blk_mono {u v : Fin s} (h : D.pos u ≤ D.pos v) : D.blk u ≤ D.blk v := by
  have := Nat.mul_le_mul_left D.d h
  exact Nat.div_le_div_right (by omega)

private theorem src_le_tgt (e : D.E) : D.blk e.1.1 ≤ D.blk e.1.2 :=
  D.blk_mono (D.pos_adj _ _ e.2).le

private theorem idx_lt_d (e : D.E) : D.idx e.1.1 e.1.2 < D.d := D.idx_lt _ _ e.2

private theorem col_le_tgt (e : D.E) : D.col e ≤ D.blk e.1.2 := by
  have := D.idx_lt_d e
  exact Nat.div_le_div_right (by unfold slot; omega)

private theorem tgt_le_col_succ (e : D.E) : D.blk e.1.2 ≤ D.col e + 1 := by
  have h1 := D.hdw
  unfold blk col
  rw [← Nat.add_div_right _ D.w_pos]
  exact Nat.div_le_div_right (by unfold slot w at *; omega)

private theorem sub_lt (e : D.E) : D.sub e < D.m := by
  unfold sub
  rw [Nat.div_lt_iff_lt_mul D.hb]
  exact Nat.mod_lt _ D.w_pos

private theorem slot_inj : Function.Injective D.slot := by
  intro e e' h
  unfold slot at h
  have h1 : D.pos e.1.2 = D.pos e'.1.2 := by
    have := congrArg (· / D.d) h
    simpa [Nat.mul_add_div D.hd, Nat.div_eq_of_lt (D.idx_lt_d e),
      Nat.div_eq_of_lt (D.idx_lt_d e')] using this
  have h2 : e.1.2 = e'.1.2 := D.pos_inj h1
  have h3' : D.idx e.1.1 e.1.2 = D.idx e'.1.1 e'.1.2 := by
    rw [h1] at h
    omega
  have h3 : D.idx e.1.1 e.1.2 = D.idx e'.1.1 e.1.2 := by
    rw [h3', h2]
  have he' : D.G.Adj e'.1.1 e.1.2 := by rw [h2]; exact e'.2
  exact Subtype.ext (Prod.ext (D.idx_inj _ _ _ e.2 he' h3) h2)

-- The vertices of the subdivision: the original vertices and `D.len e` new ones on each edge.
private abbrev V : Type := Fin s ⊕ Σ e : D.E, Fin (D.len e)

-- The label of the new vertex of `e` at layer `j`: in the column's cable below the column's
-- main block, and in the main block of that layer (a relay) at the column's own layer.
private def labMid (e : D.E) (j : ℕ) : Lab :=
  if j < D.col e then .inr (D.col e, D.sub e, j) else .inl j

-- The label of each vertex of the subdivision; the `k`-th new vertex of `e` sits at layer
-- `blk e.1 + 1 + k`.
private def lab : D.V → Lab
  | .inl v => .inl (D.blk v)
  | .inr ⟨e, k⟩ => D.labMid e (D.blk e.1.1 + 1 + k)

-- The labels that may send an edge into a part with a given label.
private def inSet : Lab → Finset Lab
  | .inl x => insert (.inl (x - 1)) ((Finset.range D.m).image fun l => .inr (x, l, x - 1))
  | .inr (c, l, j) => {.inr (c, l, j - 1), .inl (j - 1)}

-- The replacement path of an edge, as a function of the position along it.
private def pt (e : D.E) (i : Fin (D.len e + 2)) : D.V :=
  if h0 : i.val = 0 then .inl e.1.1
  else if h1 : i.val = D.len e + 1 then .inl e.1.2
  else .inr ⟨e, ⟨i.val - 1, by have := i.isLt; omega⟩⟩

private theorem pt_of_eq_zero (e : D.E) (i : Fin (D.len e + 2)) (h : i.val = 0) :
    D.pt e i = .inl e.1.1 := by
  simp [pt, h]

private theorem pt_of_eq_last (e : D.E) (i : Fin (D.len e + 2)) (h : i.val = D.len e + 1) :
    D.pt e i = .inl e.1.2 := by
  simp [pt, h]

private theorem pt_of_ne (e : D.E) (i : Fin (D.len e + 2)) (h0 : i.val ≠ 0)
    (h1 : i.val ≠ D.len e + 1) :
    D.pt e i = .inr ⟨e, ⟨i.val - 1, by have := i.isLt; omega⟩⟩ := by
  simp [pt, h0, h1]

private theorem lab_inr (e : D.E) (k : Fin (D.len e)) :
    D.lab (.inr ⟨e, k⟩) = D.labMid e (D.blk e.1.1 + 1 + k) := rfl

private theorem layer_lab_inl (v : Fin s) : layer (D.lab (.inl v)) = D.blk v := rfl

private theorem layer_labMid (e : D.E) (j : ℕ) : layer (D.labMid e j) = j := by
  unfold labMid
  split_ifs <;> rfl

private theorem inl_mem_inSet_inl (x : ℕ) : (.inl (x - 1) : Lab) ∈ D.inSet (.inl x) :=
  Finset.mem_insert_self _ _

private theorem inl_mem_inSet_labMid (e : D.E) (j : ℕ) :
    (.inl (j - 1) : Lab) ∈ D.inSet (D.labMid e j) := by
  unfold labMid
  split_ifs
  · simp [inSet]
  · exact D.inl_mem_inSet_inl j

private theorem labMid_mem_inSet_labMid (e : D.E) {j : ℕ} (hj : 1 ≤ j) (hjc : j ≤ D.col e) :
    D.labMid e (j - 1) ∈ D.inSet (D.labMid e j) := by
  have hprev : D.labMid e (j - 1) = .inr (D.col e, D.sub e, j - 1) := by
    unfold labMid
    simp only [show j - 1 < D.col e from by omega, ↓reduceIte]
  rw [hprev]
  unfold labMid
  split_ifs with hc
  · simp [inSet]
  · have hj' : j = D.col e := by omega
    subst hj'
    exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨D.sub e, by simpa using D.sub_lt e,
      rfl⟩))

private theorem labMid_mem_inSet_inl (e : D.E) {t : ℕ} (hct : D.col e ≤ t)
    (htc : t ≤ D.col e + 1) (ht : 1 ≤ t) : D.labMid e (t - 1) ∈ D.inSet (.inl t) := by
  unfold labMid
  split_ifs with hc
  · have ht' : t = D.col e := by omega
    subst ht'
    exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨D.sub e, by simpa using D.sub_lt e,
      rfl⟩))
  · exact D.inl_mem_inSet_inl t

-- Along a replacement path, consecutive vertices have equal labels, or the label rises by one
-- layer and comes from the label's in-set.
private theorem step (e : D.E) (i : ℕ) (hi : i + 1 < D.len e + 2) :
    D.lab (D.pt e ⟨i + 1, hi⟩) = D.lab (D.pt e ⟨i, by omega⟩) ∨
      (layer (D.lab (D.pt e ⟨i + 1, hi⟩)) = layer (D.lab (D.pt e ⟨i, by omega⟩)) + 1 ∧
        D.lab (D.pt e ⟨i, by omega⟩) ∈ D.inSet (D.lab (D.pt e ⟨i + 1, hi⟩))) := by
  have hat := D.src_le_tgt e
  have hct := D.col_le_tgt e
  have htc := D.tgt_le_col_succ e
  have hlen : D.len e = D.blk e.1.2 - D.blk e.1.1 - 1 := rfl
  by_cases hiL : i = D.len e
  · -- the last step, into the target vertex
    rw [D.pt_of_eq_last e _ (by simp [hiL])]
    by_cases hi0 : i = 0
    · rw [D.pt_of_eq_zero e _ hi0]
      by_cases hst : D.blk e.1.1 = D.blk e.1.2
      · left
        simp [lab, hst]
      · right
        have ha : D.blk e.1.1 = D.blk e.1.2 - 1 := by omega
        refine ⟨by simp only [lab, layer]; omega, ?_⟩
        simp only [lab]
        rw [ha]
        exact D.inl_mem_inSet_inl _
    · rw [D.pt_of_ne e _ hi0 (by simp; omega), lab_inr]
      right
      have hj : D.blk e.1.1 + 1 + (i - 1) = D.blk e.1.2 - 1 := by omega
      simp only [hj]
      refine ⟨by rw [layer_lab_inl, layer_labMid]; omega, ?_⟩
      exact D.labMid_mem_inSet_inl e hct htc (by omega)
  · -- a step into a new vertex
    rw [D.pt_of_ne e _ (by simp) (by simp; omega), lab_inr]
    simp only [Nat.add_sub_cancel]
    right
    by_cases hi0 : i = 0
    · rw [D.pt_of_eq_zero e _ hi0]
      refine ⟨by rw [layer_lab_inl, layer_labMid]; omega, ?_⟩
      have h := D.inl_mem_inSet_labMid e (D.blk e.1.1 + 1 + i)
      rwa [show D.blk e.1.1 + 1 + i - 1 = D.blk e.1.1 by omega] at h
    · rw [D.pt_of_ne e _ hi0 (by simp; omega), lab_inr]
      have hj : D.blk e.1.1 + 1 + (i - 1) = D.blk e.1.1 + 1 + i - 1 := by omega
      simp only [hj]
      refine ⟨by simp only [layer_labMid]; omega, ?_⟩
      exact D.labMid_mem_inSet_labMid e (by omega) (by omega)

end Setup

namespace Setup

variable {s : ℕ} (D : Setup s)

/-! ### Part sizes -/

private theorem mem_Ico_of_div_eq {a q x : ℕ} (hq : 0 < q) (h : a / q = x) :
    q * x ≤ a ∧ a < q * x + q := by
  have h1 := Nat.div_add_mod a q
  have h2 := Nat.mod_lt a hq
  rw [h] at h1
  omega

private theorem eq_of_slot_eq {e e' : D.E} {k : Fin (D.len e)} {k' : Fin (D.len e')}
    (h : D.slot e = D.slot e') (hk : D.blk e.1.1 + 1 + k = D.blk e'.1.1 + 1 + k') :
    (.inr ⟨e, k⟩ : D.V) = .inr ⟨e', k'⟩ := by
  obtain rfl := D.slot_inj h
  have : k = k' := Fin.ext (by omega)
  rw [this]

-- The new vertices on an edge sit strictly below the target's layer.
private theorem layer_lt_tgt (e : D.E) (k : Fin (D.len e)) : D.blk e.1.1 + 1 + k < D.blk e.1.2 := by
  have := k.isLt
  have hlen : D.len e = D.blk e.1.2 - D.blk e.1.1 - 1 := rfl
  omega

-- A vertex with a cable label is a new vertex of an edge of that column and cable.
private theorem eq_of_lab_eq_inr {z : D.V} {c l j : ℕ} (h : D.lab z = .inr (c, l, j)) :
    ∃ e k, z = .inr ⟨e, k⟩ ∧ D.col e = c ∧ D.sub e = l ∧ D.blk e.1.1 + 1 + k = j := by
  rcases z with v | ⟨e, k⟩
  · simp [lab] at h
  · rw [lab_inr] at h
    unfold labMid at h
    split_ifs at h
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨e, k, rfl, h.1, h.2.1, h.2.2⟩

-- A cable label holds at most `b` vertices: their slots are distinct and lie in one cable.
private theorem card_le_of_lab_eq_inr (T : Finset D.V) {c l j : ℕ}
    (hT : ∀ z ∈ T, D.lab z = .inr (c, l, j)) : T.card ≤ D.b := by
  let f : D.V → ℕ := fun z => match z with
    | .inl _ => 0
    | .inr ⟨e, _⟩ => D.slot e
  calc T.card ≤ (Finset.Ico (D.w * c + D.b * l) (D.w * c + D.b * l + D.b)).card := by
        refine Finset.card_le_card_of_injOn f (fun z hz => ?_) (fun z hz z' hz' hzz => ?_)
        · obtain ⟨e, k, rfl, hc, hl, -⟩ := D.eq_of_lab_eq_inr (hT z hz)
          have h1 := Nat.div_add_mod (D.slot e) D.w
          have h2 := Nat.div_add_mod (D.slot e % D.w) D.b
          have h3 := Nat.mod_lt (D.slot e % D.w) D.hb
          unfold col at hc
          unfold sub at hl
          rw [hc] at h1
          rw [hl] at h2
          simp only [Finset.coe_Ico, Set.mem_Ico]
          change D.w * c + D.b * l ≤ D.slot e ∧ D.slot e < D.w * c + D.b * l + D.b
          omega
        · obtain ⟨e, k, rfl, -, -, hk⟩ := D.eq_of_lab_eq_inr (hT z hz)
          obtain ⟨e', k', rfl, -, -, hk'⟩ := D.eq_of_lab_eq_inr (hT z' hz')
          exact D.eq_of_slot_eq hzz (hk.trans hk'.symm)
    _ = D.b := by simp

-- With one cable per block, a main label holds at most `b` vertices: each original vertex is
-- sent to its last slot and each relay to its slot, all in the block's column.
private theorem card_le_of_lab_eq_inl_of_m_eq_one (hm1 : D.m = 1) (T : Finset D.V) {x : ℕ}
    (hT : ∀ z ∈ T, D.lab z = .inl x) : T.card ≤ D.b := by
  have hw : D.w = D.b := by simp [w, hm1]
  -- a relay of label `.inl x` lies on an edge whose column is `x` and whose target is in `x + 1`
  have hrelay : ∀ (e : D.E) (k : Fin (D.len e)), D.lab (.inr ⟨e, k⟩) = .inl x →
      D.col e = x ∧ D.blk e.1.2 = x + 1 := by
    intro e k h
    have hlt := D.layer_lt_tgt e k
    have htc := D.tgt_le_col_succ e
    rw [lab_inr] at h
    unfold labMid at h
    split_ifs at h with hc
    simp only [Sum.inl.injEq] at h
    omega
  let f : D.V → ℕ := fun z => match z with
    | .inl v => D.d * D.pos v + D.d - 1
    | .inr ⟨e, _⟩ => D.slot e
  calc T.card ≤ (Finset.Ico (D.w * x) (D.w * x + D.w)).card := by
        refine Finset.card_le_card_of_injOn f (fun z hz => ?_) (fun z hz z' hz' hzz => ?_)
        · simp only [Finset.coe_Ico, Set.mem_Ico]
          rcases z with v | ⟨e, k⟩
          · have h := hT _ hz
            simp only [lab, Sum.inl.injEq] at h
            exact mem_Ico_of_div_eq D.w_pos h
          · exact mem_Ico_of_div_eq D.w_pos (hrelay e k (hT _ hz)).1
        · have hd := D.hd
          -- an original vertex and a relay never share a slot
          have hmix : ∀ (v : Fin s) (e : D.E) (k : Fin (D.len e)), D.lab (.inl v) = .inl x →
              D.lab (.inr ⟨e, k⟩) = .inl x → D.d * D.pos v + D.d - 1 ≠ D.slot e := by
            intro v e k hv he
            simp only [lab, Sum.inl.injEq] at hv
            have hpos : D.pos v < D.pos e.1.2 := by
              by_contra hle
              have := D.blk_mono (not_lt.1 hle)
              have := (hrelay e k he).2
              omega
            have := Nat.mul_le_mul_left D.d (Nat.succ_le_of_lt hpos)
            unfold slot
            rw [Nat.mul_succ] at this
            omega
          rcases z with v | ⟨e, k⟩ <;> rcases z' with v' | ⟨e', k'⟩
          · have h : D.d * D.pos v = D.d * D.pos v' := by
              change D.d * D.pos v + D.d - 1 = D.d * D.pos v' + D.d - 1 at hzz
              omega
            rw [D.pos_inj (Nat.eq_of_mul_eq_mul_left D.hd h)]
          · exact absurd hzz (hmix v e' k' (hT _ hz) (hT _ hz'))
          · exact absurd hzz.symm (hmix v' e k (hT _ hz') (hT _ hz))
          · have hk := hT _ hz
            have hk' := hT _ hz'
            rw [lab_inr] at hk hk'
            unfold labMid at hk hk'
            split_ifs at hk hk'
            simp only [Sum.inl.injEq] at hk hk'
            exact D.eq_of_slot_eq hzz (hk.trans hk'.symm)
    _ = D.b := by simp [hw]

private theorem blk_eq_of_m_eq_d (hmd : D.m = D.d) (v : Fin s) : D.blk v = D.pos v / D.b := by
  unfold blk w
  rw [hmd, ← Nat.div_div_eq_div_mul, show D.d * D.pos v + D.d - 1 = D.d * D.pos v + (D.d - 1) by
    have := D.hd; omega, Nat.mul_add_div D.hd,
    Nat.div_eq_of_lt (show D.d - 1 < D.d by have := D.hd; omega), Nat.add_zero]

private theorem col_eq_of_m_eq_d (hmd : D.m = D.d) (e : D.E) : D.col e = D.blk e.1.2 := by
  rw [D.blk_eq_of_m_eq_d hmd]
  unfold col slot w
  rw [hmd, ← Nat.div_div_eq_div_mul, Nat.mul_add_div D.hd, Nat.div_eq_of_lt (D.idx_lt_d e),
    Nat.add_zero]

-- With `d` cables per block there are no relays, and a main label holds at most `b` original
-- vertices, of consecutive positions.
private theorem card_le_of_lab_eq_inl_of_m_eq_d (hmd : D.m = D.d) (T : Finset D.V) {x : ℕ}
    (hT : ∀ z ∈ T, D.lab z = .inl x) : T.card ≤ D.b := by
  have hT' : ∀ z ∈ T, ∃ v, z = .inl v ∧ D.pos v / D.b = x := by
    intro z hz
    have h := hT z hz
    rcases z with v | ⟨e, k⟩
    · simp only [lab, Sum.inl.injEq] at h
      exact ⟨v, rfl, (D.blk_eq_of_m_eq_d hmd v).symm.trans h⟩
    · have hlt := D.layer_lt_tgt e k
      rw [lab_inr] at h
      unfold labMid at h
      simp only [show D.blk e.1.1 + 1 + k < D.col e by rw [D.col_eq_of_m_eq_d hmd]; exact hlt,
        ↓reduceIte] at h
      simp at h
  let f : D.V → ℕ := fun z => match z with
    | .inl v => D.pos v
    | .inr _ => 0
  calc T.card ≤ (Finset.Ico (D.b * x) (D.b * x + D.b)).card := by
        refine Finset.card_le_card_of_injOn f (fun z hz => ?_) (fun z hz z' hz' hzz => ?_)
        · obtain ⟨v, rfl, hv⟩ := hT' z hz
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact mem_Ico_of_div_eq D.hb hv
        · obtain ⟨v, rfl, -⟩ := hT' z hz
          obtain ⟨v', rfl, -⟩ := hT' z' hz'
          rw [D.pos_inj hzz]
    _ = D.b := by simp

/-! ### Depth -/

private theorem blk_le (hs : 0 < s) (v : Fin s) : D.blk v ≤ (D.d * s - 1) / D.w := by
  have h1 := Nat.mul_le_mul_left D.d (Nat.le_sub_one_of_lt (D.pos_lt v))
  have h2 := Nat.mul_sub_one D.d s
  have h3 : D.d ≤ D.d * s := Nat.le_mul_of_pos_right _ hs
  exact Nat.div_le_div_right (by omega)

private theorem layer_lab_le (hs : 0 < s) (z : D.V) : layer (D.lab z) ≤ (D.d * s - 1) / D.w := by
  rcases z with v | ⟨e, k⟩
  · exact D.blk_le hs v
  · rw [lab_inr, layer_labMid]
    exact (D.layer_lt_tgt e k).le.trans (D.blk_le hs _)

end Setup

namespace Setup

variable {s : ℕ} (D : Setup s)

/-! ### The subdivision -/

private noncomputable instance instFintypeE : Fintype D.E := by
  classical exact inferInstance

-- An enumeration of the vertices of the subdivision.
private noncomputable def φ : D.V ≃ Fin (Fintype.card D.V) := Fintype.equivFin D.V

private noncomputable def ι : Fin s ↪ Fin (Fintype.card D.V) :=
  ⟨fun v => D.φ (.inl v), fun _ _ h => Sum.inl_injective (D.φ.injective h)⟩

private noncomputable def interior (e : D.E) : List (Fin (Fintype.card D.V)) :=
  List.ofFn fun k : Fin (D.len e) => D.φ (.inr ⟨e, k⟩)

private noncomputable def path (e : D.E) : List (Fin (Fintype.card D.V)) :=
  D.ι e.val.1 :: (D.interior e ++ [D.ι e.val.2])

-- The subdivision: its edges are the consecutive pairs of the replacement paths.
private noncomputable def H : Digraph (Fin (Fintype.card D.V)) where
  Adj u v := ∃ e, (u, v) ∈ (D.path e).zip (D.path e).tail

private theorem path_eq (e : D.E) : D.path e = (List.ofFn (D.pt e)).map D.φ := by
  rw [List.ofFn_succ, List.ofFn_succ', D.pt_of_eq_zero e 0 rfl, D.pt_of_eq_last e _ (by simp)]
  simp only [List.map_cons, List.concat_eq_append, List.map_append, List.map_ofFn, List.map_nil]
  refine congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) (List.ofFn_inj.2 (funext fun k => ?_)) rfl)
  rw [Function.comp_apply, D.pt_of_ne e _ (by simp) (by simp; omega)]
  simp

private theorem pt_injective (e : D.E) : Function.Injective (D.pt e) := by
  have hne : e.1.1 ≠ e.1.2 := fun h => (D.pos_adj _ _ e.2).ne (congrArg D.pos h)
  intro i i' h
  apply Fin.ext
  have hi := i.isLt
  have hi' := i'.isLt
  by_cases h0 : i.val = 0 <;> by_cases h0' : i'.val = 0
  · omega
  · by_cases h1' : i'.val = D.len e + 1
    · rw [D.pt_of_eq_zero e i h0, D.pt_of_eq_last e i' h1'] at h
      exact absurd (Sum.inl_injective h) hne
    · rw [D.pt_of_eq_zero e i h0, D.pt_of_ne e i' h0' h1'] at h
      simp at h
  · by_cases h1 : i.val = D.len e + 1
    · rw [D.pt_of_eq_last e i h1, D.pt_of_eq_zero e i' h0'] at h
      exact absurd (Sum.inl_injective h).symm hne
    · rw [D.pt_of_ne e i h0 h1, D.pt_of_eq_zero e i' h0'] at h
      simp at h
  · by_cases h1 : i.val = D.len e + 1 <;> by_cases h1' : i'.val = D.len e + 1
    · omega
    · rw [D.pt_of_eq_last e i h1, D.pt_of_ne e i' h0' h1'] at h
      simp at h
    · rw [D.pt_of_ne e i h0 h1, D.pt_of_eq_last e i' h1'] at h
      simp at h
    · rw [D.pt_of_ne e i h0 h1, D.pt_of_ne e i' h0' h1'] at h
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at h
      omega

private theorem isSubdivision : IsSubdivision D.G D.H := by
  refine ⟨D.ι, D.interior, fun e => ⟨?_, ?_⟩, fun e v hv u huv => ?_,
    fun e f hef v hve hvf => ?_, fun v => ?_, fun u v => Iff.rfl⟩
  · change (D.path e).Nodup
    rw [D.path_eq]
    exact (List.nodup_ofFn.2 (D.pt_injective e)).map D.φ.injective
  · exact (isChain_mem_zip_tail (D.path e)).imp fun x y h => ⟨e, h⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
    exact Sum.inr_ne_inl (D.φ.injective huv)
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hve
    obtain ⟨k', hk'⟩ := List.mem_ofFn.1 hvf
    have h := D.φ.injective hk'
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
    exact hef h.1.symm
  · rcases h : D.φ.symm v with u | ⟨e, k⟩
    · exact Or.inl ⟨u, by rw [show D.ι u = D.φ (.inl u) from rfl, ← h, Equiv.apply_symm_apply]⟩
    · exact Or.inr ⟨e, List.mem_ofFn.2 ⟨k, by rw [← h, Equiv.apply_symm_apply]⟩⟩

/-! ### The partition and its quotient -/

private noncomputable def labN (z : Fin (Fintype.card D.V)) : Lab := D.lab (D.φ.symm z)

-- The parts: the vertices of the subdivision with a common label.
private noncomputable def P : Finpartition (Finset.univ : Finset (Fin (Fintype.card D.V))) := by
  classical exact Finpartition.ofSetoid (Setoid.ker D.labN)

private theorem mem_part_iff {A : Finset (Fin (Fintype.card D.V))} (hA : A ∈ D.P.parts)
    {a z : Fin (Fintype.card D.V)} (ha : a ∈ A) : z ∈ A ↔ D.labN z = D.labN a := by
  classical
  have h := D.P.part_eq_of_mem hA ha
  rw [← h]
  unfold P
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, eq_comm]

-- The label of a part.
private noncomputable def labP (A : {A // A ∈ D.P.parts}) : Lab :=
  D.labN (D.P.nonempty_of_mem_parts A.2).choose

private theorem labN_eq_labP {A : {A // A ∈ D.P.parts}} {z : Fin (Fintype.card D.V)}
    (hz : z ∈ A.1) : D.labN z = D.labP A :=
  (D.mem_part_iff A.2 (D.P.nonempty_of_mem_parts A.2).choose_spec).1 hz

private theorem labP_injective : Function.Injective D.labP := by
  intro A B h
  apply Subtype.ext
  ext z
  rw [D.mem_part_iff A.2 (D.P.nonempty_of_mem_parts A.2).choose_spec,
    D.mem_part_iff B.2 (D.P.nonempty_of_mem_parts B.2).choose_spec]
  exact Eq.congr_right h

private theorem H_adj {u v : Fin (Fintype.card D.V)} (h : D.H.Adj u v) :
    D.labN v = D.labN u ∨
      (layer (D.labN v) = layer (D.labN u) + 1 ∧ D.labN u ∈ D.inSet (D.labN v)) := by
  obtain ⟨e, he⟩ := h
  rw [D.path_eq, mem_zip_tail_iff] at he
  obtain ⟨i, hi, hu, hv⟩ := he
  simp only [List.length_map, List.length_ofFn] at hi
  simp only [List.getElem_map, List.getElem_ofFn] at hu hv
  subst hu hv
  simpa [labN] using D.step e i hi

private theorem quotient_adj {A B : {A // A ∈ D.P.parts}} (h : (quotient D.H D.P).Adj B A) :
    layer (D.labP A) = layer (D.labP B) + 1 ∧ D.labP B ∈ D.inSet (D.labP A) := by
  obtain ⟨hne, u, hu, v, hv, huv⟩ := h
  rw [← D.labN_eq_labP hu, ← D.labN_eq_labP hv]
  rcases D.H_adj huv with heq | h
  · refine absurd (D.labP_injective ?_) hne
    rw [← D.labN_eq_labP hu, ← D.labN_eq_labP hv, heq]
  · exact h

private theorem card_inSet_le (l : Lab) : (D.inSet l).card ≤ D.m + 1 := by
  rcases l with x | ⟨c, l, j⟩
  · refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact Finset.card_image_le.trans (by simp)
  · have := D.hm
    exact Finset.card_le_two.trans (by omega)

private theorem layer_labP_le (hs : 0 < s) (A : {A // A ∈ D.P.parts}) :
    layer (D.labP A) ≤ (D.d * s - 1) / D.w :=
  D.layer_lab_le hs _

private theorem length_le_of_isChain (hs : 0 < s) :
    ∀ (l : List {A // A ∈ D.P.parts}) (A : {A // A ∈ D.P.parts}),
      (A :: l).IsChain (quotient D.H D.P).Adj →
        l.length + layer (D.labP A) ≤ (D.d * s - 1) / D.w
  | [], A, _ => by simpa using D.layer_labP_le hs A
  | B :: l, A, h => by
    rw [List.isChain_cons_cons] at h
    have := length_le_of_isChain hs l B h.2
    have := (D.quotient_adj h.1).1
    simp only [List.length_cons]
    omega

private theorem hasBoundedPartition (hs : 0 < s)
    (hsize : ∀ (T : Finset D.V) (l : Lab), (∀ z ∈ T, D.lab z = l) → T.card ≤ D.b) :
    HasBoundedPartition D.G D.b (D.m + 1) (fun ℓ => D.m * D.b * ℓ < D.d * s) := by
  classical
  refine ⟨_, D.H, D.isSubdivision, D.P, fun A hA => ?_, ?_, fun A => ?_, fun p hp _ => ?_⟩
  · obtain ⟨a, ha⟩ := D.P.nonempty_of_mem_parts hA
    rw [← Finset.card_map D.φ.symm.toEmbedding]
    refine hsize _ (D.labN a) fun z hz => ?_
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    exact (D.mem_part_iff hA ha).1 hz'
  · refine Subrelation.wf (fun {B A} h => ?_)
      (InvImage.wf (fun A => layer (D.labP A)) wellFounded_lt)
    have := (D.quotient_adj h).1
    change layer (D.labP B) < layer (D.labP A)
    omega
  · calc ({B | (quotient D.H D.P).Adj B A} : Set _).ncard
        ≤ (↑(D.inSet (D.labP A)) : Set Lab).ncard :=
          Set.ncard_le_ncard_of_injOn D.labP (fun B hB => (D.quotient_adj hB).2)
            D.labP_injective.injOn (Finset.finite_toSet _)
      _ = (D.inSet (D.labP A)).card := Set.ncard_coe_finset _
      _ ≤ D.m + 1 := D.card_inSet_le _
  · have hds := Nat.mul_pos D.hd hs
    have hL : p.length - 1 ≤ (D.d * s - 1) / D.w := by
      rcases p with _ | ⟨A, l⟩
      · simp
      · simpa using (Nat.le_add_right _ _).trans (D.length_le_of_isChain hs l A hp)
    calc D.m * D.b * (p.length - 1) ≤ D.w * ((D.d * s - 1) / D.w) := Nat.mul_le_mul_left _ hL
      _ ≤ D.d * s - 1 := Nat.mul_div_le _ _
      _ < D.d * s := by omega

end Setup

/-! ### The two partitions -/

private theorem HasBoundedPartition.mono {s : ℕ} {G : Digraph (Fin s)} {b k k' : ℕ}
    {P Q : ℕ → Prop} (hk : k ≤ k') (hPQ : ∀ ℓ, P ℓ → Q ℓ) (h : HasBoundedPartition G b k P) :
    HasBoundedPartition G b k' Q := by
  obtain ⟨n, H, hH, P', h1, h2, h3, h4⟩ := h
  exact ⟨n, H, hH, P', h1, h2, fun A => (h3 A).trans hk, fun p hp hn => hPQ _ (h4 p hp hn)⟩

-- The construction with `m` cables per block, for `m = 1` and `m = d`.
private theorem hasBoundedPartition_cables {s d b m : ℕ} (G : Digraph (Fin s))
    (hdag : WellFounded G.Adj) (hdeg : ∀ v, ({u | G.Adj u v} : Set (Fin s)).ncard ≤ d)
    (hd : 0 < d) (hdb : d ≤ b) (hs : 0 < s) (hm : m = 1 ∨ m = d) :
    HasBoundedPartition G b (m + 1) (fun ℓ => m * b * ℓ < d * s) := by
  obtain ⟨pos, hlt, hinj, hadj⟩ := exists_topological_position G hdag
  obtain ⟨idx, hidx, hidxinj⟩ := exists_inIndex G hdeg
  have hm0 : 0 < m := by omega
  have hdw : d ≤ m * b := by
    rcases hm with rfl | rfl
    · omega
    · exact Nat.le_mul_of_pos_right _ (by omega)
  let D : Setup s := ⟨G, d, b, m, pos, idx, hd, by omega, hm0, hdw, hlt, hinj, hadj, hidx, hidxinj⟩
  refine D.hasBoundedPartition hs fun T l hT => ?_
  rcases l with x | ⟨c, l, j⟩
  · rcases hm with hm | hm
    · exact D.card_le_of_lab_eq_inl_of_m_eq_one hm T hT
    · exact D.card_le_of_lab_eq_inl_of_m_eq_d hm T hT
  · exact D.card_le_of_lab_eq_inr T hT

/-- **Low-degree partitions of DAGs of in-degree at most $d$.** Let $G$ be a directed acyclic
graph on $s \ge 1$ vertices in which every vertex has in-degree at most $d$, where $d \ge 1$,
and let $b \ge d$ be an integer. Then $G$ has a subdivision $G'$, obtained by replacing each
edge by a directed path through new vertices (possibly none), and a partition $P$ of the
vertices of $G'$ into parts of at most $b$ vertices, such that the quotient $G'/P$ is acyclic,
every vertex of $G'/P$ has in-degree at most $2$, and every directed path in $G'/P$ with
$\ell$ edges satisfies $b \ell < d s$. It also has a subdivision and a partition into parts of
at most $b$ vertices whose quotient is acyclic, has in-degree at most $d + 1$, and has
$b \ell \le s$ for every directed path with $\ell$ edges.

The quotient $G'/P$ has one vertex per part and an edge from a part $A$ to a different part
$B$ whenever some edge of $G'$ goes from a vertex of $A$ to a vertex of $B$. Acyclicity is
expressed by well-founded adjacency.

Source: derived here. [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit
Evaluation* (Lemma 1.5 and footnote 3)][shalunov2025circuit] states both partitions for
maximum in-degree $d > 1$ and an integer $b$ with $d \le b \le s$. -/
public theorem shalunov_dag_partition (s d b : ℕ) (G : Digraph (Fin s))
    (hdag : WellFounded G.Adj) (hdeg : ∀ v, ({u | G.Adj u v} : Set (Fin s)).ncard ≤ d)
    (hd : 0 < d) (hdb : d ≤ b) (hs : 0 < s) :
    HasBoundedPartition G b 2 (fun ℓ => b * ℓ < d * s) ∧
      HasBoundedPartition G b (d + 1) (fun ℓ => b * ℓ ≤ s) := by
  refine ⟨?_, ?_⟩
  · simpa using hasBoundedPartition_cables (m := 1) G hdag hdeg hd hdb hs (Or.inl rfl)
  · refine HasBoundedPartition.mono le_rfl (fun ℓ h => ?_)
      (hasBoundedPartition_cables (m := d) G hdag hdeg hd hdb hs (Or.inr rfl))
    rw [Nat.mul_assoc] at h
    exact (Nat.lt_of_mul_lt_mul_left h).le

/-- **Shalunov's low-degree DAG partition lemma.** A finite DAG on `s` vertices with
maximum in-degree `d > 1` admits, for every integer `d ≤ b ≤ s`, a subdivision and
partition into parts of size at most `b` whose acyclic quotient has in-degree at most
`2` and every directed path has fewer than `d * s / b` edges. The refinement permits
in-degree at most `d + 1` and depth at most `s / b`.

Acyclicity is expressed by well-founded adjacency on a finite vertex type. Quotient
self-loops are discarded, and path length counts edges. Bounds are cross-multiplied
by positive `b` to avoid truncated natural-number division.

Source: Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation",
CCC (2026), arXiv:2504.20950. -/
public theorem shalunov_dag_partition_wanted
    (s d b : ℕ) (G : Digraph (Fin s))
    (hdag : WellFounded G.Adj)
    (hdegree : (∀ v, ({u | G.Adj u v} : Set (Fin s)).ncard ≤ d) ∧
      ∃ v, ({u | G.Adj u v} : Set (Fin s)).ncard = d)
    (hd : 1 < d) (hdb : d ≤ b) (hbs : b ≤ s) :
    HasBoundedPartition G b 2 (fun ℓ => b * ℓ < d * s) ∧
      HasBoundedPartition G b (d + 1) (fun ℓ => b * ℓ ≤ s) := by
  exact shalunov_dag_partition s d b G hdag hdegree.1 (by omega) hdb (by omega)

end MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition
