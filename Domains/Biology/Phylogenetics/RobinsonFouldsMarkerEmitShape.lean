/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerEmitInput

/-!
# The unit-marker reduction on the stack machine, part 2: the output in reading order

The positive output of `markerReduce` is the canonical code of `markerInput q triple`. This module
writes that word with the vertex labels and the two parent-edge lists of the unit-marker trees as
explicit lists in vertex order: the hub and the anchor, then the left gadgets one after another,
then the triple branches, each a junction, its marker and three gadgets. The machine of the next
module emits exactly these lists, and the threshold field exactly as `markerInput` writes it.

The construction and its proof are derived here.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit

open MetaMathlibExt BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete

/-! ### The lists in vertex order -/

/-- **The labels of a gadget whose leaves carry the four labels from `b`**: three internal
vertices, then the leaves `b`, `b + 1`, `b + 2`, `b + 3`.

Source: derived here. -/
def gadgetLabels (b : ℕ) : List ℕ := [0, 0, 0, b, b + 1, b + 2, b + 3]

/-- **The labels of the triple branches** from branch `j` on, for rows `rows` among `m`: the
junction, the marker `j + 1`, and a gadget for each entry `e` of the row, with leaves from
`m + 1 + 4e`.

Source: derived here. -/
def blockLabels (m : ℕ) : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | j, r :: rs => [0, j + 1] ++ r.flatMap (fun e => gadgetLabels (m + 1 + 4 * e)) ++
      blockLabels m (j + 1) rs

/-- **The vertex labels of a unit-marker tree** for `n` elements and rows `rows`, in vertex order.

Source: derived here. -/
def labelSeq (n : ℕ) (rows : List (List ℕ)) : List ℕ :=
  [0, 0] ++ (List.range n).flatMap (fun s => gadgetLabels (rows.length + 1 + 4 * s)) ++
    blockLabels rows.length 0 rows

/-- **The parent edges of a gadget** rooted at index `R` whose root hangs from `P`. The root's two
children are `R + 1` and `R + 2`; the four leaves `R + 3`, …, `R + 6` hang from them in the
straight or the crossed pattern.

Source: derived here. -/
def gadgetEdges (crossed : Bool) (R P : ℕ) : List (ℕ × ℕ) :=
  [(R, P), (R + 1, R), (R + 2, R), (R + 3, R + 1), (R + 4, R + if crossed then 2 else 1),
    (R + 5, R + if crossed then 1 else 2), (R + 6, R + 2)]

/-- **The parent edges of a triple branch** with junction index `J`: the junction hangs from the
hub, the marker from the junction, and the three gadgets from the junction.

Source: derived here. -/
def blockEdges (crossed : Bool) (J : ℕ) : List (ℕ × ℕ) :=
  [(J, 0), (J + 1, J)] ++ gadgetEdges crossed (J + 2) J ++ gadgetEdges crossed (J + 9) J ++
    gadgetEdges crossed (J + 16) J

/-- **The parent edges of a unit-marker tree** for `n` elements and `m` rows, in vertex order.
The left gadgets have pattern `r`, the branch gadgets the other one.

Source: derived here. -/
def edgeSeq (r : Bool) (n m : ℕ) : List (ℕ × ℕ) :=
  [(1, 0)] ++ (List.range n).flatMap (fun s => gadgetEdges r (2 + 7 * s) 0) ++
    (List.range m).flatMap (fun j => blockEdges (!r) (2 + (n * 7 + 23 * j)))

/-- **Frames of a list of edges**, the canonical code of the list.

Source: derived here. -/
def edgeFrames (l : List (ℕ × ℕ)) : List Bool :=
  l.flatMap fun e => delimit (delimit (encodeNat e.1) ++ encodeNat e.2)

/-- **The canonical code of a tree** with labels `labels` and edges `edges`.

Source: derived here. -/
def treeWord (labels : List ℕ) (edges : List (ℕ × ℕ)) : List Bool :=
  delimit (natFrames labels) ++ edgeFrames edges

/-- **The positive output** for `n` elements, rows `rows` and cover size `q`: the two trees and
the threshold field `2 * (2 * (3m - n) + q)` of `markerInput`.

Source: derived here. -/
def outWord (n : ℕ) (rows : List (List ℕ)) (q : ℕ) : List Bool :=
  delimit (treeWord (labelSeq n rows) (edgeSeq false n rows.length)) ++
    (delimit (treeWord (labelSeq n rows) (edgeSeq true n rows.length)) ++
      (delimit [false] ++ encodeNat (2 * (2 * (3 * rows.length - n) + q))))

/-! ### Splitting the vertex order -/

private theorem ofFn_vertex {α : Type} {n m : ℕ} (g : Fin (2 + (n * 7 + m * (2 + 3 * 7))) → α) :
    List.ofFn g = [g ⟨0, by omega⟩, g ⟨1, by omega⟩] ++
      (List.ofFn fun s : Fin n => List.ofFn fun v : Fin 7 =>
        g ⟨2 + (v.val + 7 * s.val), by have := s.isLt; have := v.isLt; omega⟩).flatten ++
      (List.ofFn fun j : Fin m => List.ofFn fun k : Fin (2 + 3 * 7) =>
        g ⟨2 + (n * 7 + (k.val + (2 + 3 * 7) * j.val)), by
          have := j.isLt; have := k.isLt; omega⟩).flatten := by
  rw [List.ofFn_add, List.ofFn_add, List.ofFn_mul, List.ofFn_mul, List.append_assoc]
  congr 1
  congr 1
  · congr 1; congr 1; funext s; congr 1; funext v; congr 1; ext; simp; ring
  · congr 1; congr 1; funext j; congr 1; funext k; congr 1; ext; simp; ring

private theorem ofFn_block {α : Type} (g : Fin (2 + 3 * 7) → α) :
    List.ofFn g = [g 0, g 1] ++ (List.ofFn fun i : Fin 3 => List.ofFn fun v : Fin 7 =>
      g ⟨2 + (v.val + 7 * i.val), by have := i.isLt; have := v.isLt; omega⟩).flatten := by
  rw [List.ofFn_add, List.ofFn_mul]
  congr 1

private theorem ofFn_range_flatten {α : Type} (n : ℕ) (F : ℕ → List α) :
    (List.ofFn fun s : Fin n => F s.val).flatten = (List.range n).flatMap F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.range_succ,
      List.flatMap_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_nil]
    rw [ih]

private theorem vi_symm_left {n m : ℕ} (s : Fin n) (v : Fin 7)
    (h : 2 + (v.val + 7 * s.val) < 2 + (n * 7 + m * (2 + 3 * 7))) :
    (vertexIndex n m).symm ⟨2 + (v.val + 7 * s.val), h⟩ = .inr (.inl (s, v)) := by
  rw [Equiv.symm_apply_eq]; rfl

private theorem vi_symm_block {n m : ℕ} (j : Fin m) (k : Fin (2 + 3 * 7))
    (h : 2 + (n * 7 + (k.val + (2 + 3 * 7) * j.val)) < 2 + (n * 7 + m * (2 + 3 * 7))) :
    (vertexIndex n m).symm ⟨2 + (n * 7 + (k.val + (2 + 3 * 7) * j.val)), h⟩ =
      .inr (.inr (j, blockIndex.symm k)) := by
  rw [Equiv.symm_apply_eq]
  ext
  change _ = 2 + (n * 7 + ((blockIndex (blockIndex.symm k)).val + (2 + 3 * 7) * j.val))
  rw [Equiv.apply_symm_apply]

private theorem vi_symm_junction {n m : ℕ} (j : Fin m) (v : Fin 2)
    (h : 2 + (n * 7 + (v.val + (2 + 3 * 7) * j.val)) < 2 + (n * 7 + m * (2 + 3 * 7))) :
    (vertexIndex n m).symm ⟨2 + (n * 7 + (v.val + (2 + 3 * 7) * j.val)), h⟩ =
      .inr (.inr (j, .inl v)) := by
  rw [Equiv.symm_apply_eq]; rfl

private theorem vi_symm_right {n m : ℕ} (j : Fin m) (i : Fin 3) (v : Fin 7)
    (h : 2 + (n * 7 + ((2 + (v.val + 7 * i.val)) + (2 + 3 * 7) * j.val)) <
      2 + (n * 7 + m * (2 + 3 * 7))) :
    (vertexIndex n m).symm ⟨2 + (n * 7 + ((2 + (v.val + 7 * i.val)) + (2 + 3 * 7) * j.val)), h⟩ =
      .inr (.inr (j, .inr (i, v))) := by
  rw [Equiv.symm_apply_eq]; rfl

/-! ### The labels -/

private theorem left_labels {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (s : Fin n) :
    (List.ofFn fun v : Fin 7 => vertexLabel triple (.inr (.inl (s, v)))) =
      gadgetLabels (m + 1 + 4 * s.val) := rfl

private theorem block_labels {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (j : Fin m) :
    (List.ofFn fun k : Fin (2 + 3 * 7) =>
      vertexLabel triple (.inr (.inr (j, blockIndex.symm k)))) =
      [0, j.val + 1] ++ (List.ofFn fun k : Fin 3 =>
        gadgetLabels (m + 1 + 4 * (triple j k).val)).flatten := rfl

/-- **The vertex labels in vertex order**, for any triple map.

Source: derived here. -/
theorem vertexLabels_eq {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) :
    vertexLabels triple = [0, 0] ++
      (List.range n).flatMap (fun s => gadgetLabels (m + 1 + 4 * s)) ++
      (List.ofFn fun j : Fin m => [0, j.val + 1] ++
        (List.ofFn fun k : Fin 3 =>
          gadgetLabels (m + 1 + 4 * (triple j k).val)).flatten).flatten := by
  unfold vertexLabels
  rw [ofFn_vertex]
  simp only [Function.comp, vi_symm_left, vi_symm_block, left_labels, block_labels]
  rw [← ofFn_range_flatten]
  rfl

private theorem blockLabels_ofFn (m : ℕ) : ∀ (j₀ : ℕ) (rows : List (List ℕ)),
    blockLabels m j₀ rows = (List.ofFn fun j : Fin rows.length => [0, j₀ + j.val + 1] ++
      (rows.get j).flatMap (fun e => gadgetLabels (m + 1 + 4 * e))).flatten := by
  intro j₀ rows
  induction rows generalizing j₀ with
  | nil => rfl
  | cons r rs ih =>
    rw [blockLabels, ih (j₀ + 1), List.ofFn_succ, List.flatten_cons]
    simp only [Fin.val_zero, Nat.add_zero, List.get_eq_getElem, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, List.append_assoc]
    congr 3
    congr 1
    funext j
    rw [show j₀ + 1 + j.val + 1 = j₀ + (j.val + 1) + 1 by omega]

private theorem ofFn_tripleAt (i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance)
    (hw : ExactCoverBy3Sets.WellFormed i) (j : Fin i.2.length) (G : ℕ → List ℕ) :
    (List.ofFn fun k : Fin 3 => G (ExactCoverBy3Sets.tripleAt i hw j k).val).flatten =
      (i.2.get j).flatMap G := by
  have hr := (hw (i.2.get j) (List.get_mem _ _)).1
  rw [List.flatMap, ← List.ofFn_get (i.2.get j), List.map_ofFn]
  rw [List.ofFn_congr hr]
  rfl

/-- **The vertex labels of the trees of a well-formed instance**: `labelSeq` of its rows.

Source: derived here. -/
theorem vertexLabels_tripleAt (i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance)
    (hw : ExactCoverBy3Sets.WellFormed i) :
    vertexLabels (ExactCoverBy3Sets.tripleAt i hw) = labelSeq (3 * i.1) i.2 := by
  rw [vertexLabels_eq, labelSeq, blockLabels_ofFn]
  simp only [Nat.zero_add]
  congr 2
  congr 1
  funext j
  congr 1
  exact ofFn_tripleAt i hw j (fun e => gadgetLabels (i.2.length + 1 + 4 * e))

/-! ### The edges -/

private theorem filter_map_eq_flatMap {α β : Type} (l : List α) (p : α → Bool) (f : α → β) :
    (l.filter p).map f = l.flatMap (fun x => if p x then [f x] else []) := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

private theorem parentEdges_eq {L : ℕ} (root : Fin L) (parent : Fin L → Fin L) :
    parentEdges root parent =
      (List.ofFn fun v : Fin L => if v ≠ root then [(v.val, (parent v).val)] else []).flatten := by
  unfold parentEdges
  rw [filter_map_eq_flatMap, List.flatMap, List.ofFn_eq_map]
  simp

-- The edge of the vertex with index `i`, empty for the hub.
private def edgeAt {n m : ℕ} (r : Bool) (i : Fin (2 + (n * 7 + m * (2 + 3 * 7)))) :
    List (ℕ × ℕ) :=
  if i.val = 0 then []
  else [(i.val, (vertexIndex n m (vertexParent r ((vertexIndex n m).symm i))).val)]

private theorem tree_edges_eq {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (r : Bool) :
    (unitMarkerTree triple r).2 = (List.ofFn fun i => edgeAt (n := n) (m := m) r i).flatten := by
  unfold unitMarkerTree parentTreeCode
  simp only
  rw [parentEdges_eq]
  have hL : (vertexLabels triple).length = 2 + (n * 7 + m * (2 + 3 * 7)) := by
    simp [vertexLabels]
  rw [List.ofFn_congr hL]
  congr 1
  congr 1
  funext i
  unfold edgeAt
  have hval : ∀ x : Vertex n m, (vertexToCode triple x).val = (vertexIndex n m x).val := by
    intro x; simp [vertexToCode]
  have hsymm : (vertexToCode triple).symm (Fin.cast hL.symm i) = (vertexIndex n m).symm i := by
    simp [vertexToCode]
  have hroot : (vertexToCode triple hub).val = 0 := by rw [hval]; rfl
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi, ite_eq_right]
    intro h; apply h; ext; rw [hroot]; simpa using hi
  · rw [ite_eq_right hi, ite_eq_left]
    · rw [hsymm, hval]; rfl
    · intro h; apply hi; have := congrArg Fin.val h; rw [hroot] at this; simpa using this

private theorem edgeAt_left {n m : ℕ} (r : Bool) (s : Fin n) (v : Fin 7)
    (h : 2 + (v.val + 7 * s.val) < 2 + (n * 7 + m * (2 + 3 * 7))) :
    edgeAt (n := n) (m := m) r ⟨2 + (v.val + 7 * s.val), h⟩ =
      [(2 + (v.val + 7 * s.val),
        if v = 0 then 0 else 2 + ((gadgetParent r v).val + 7 * s.val))] := by
  unfold edgeAt
  rw [ite_eq_right (by simp), vi_symm_left]
  by_cases hv : v = 0
  · simp only [vertexParent, ite_eq_left hv]; rfl
  · simp only [vertexParent, ite_eq_right hv]; rfl

private theorem left_edges {n m : ℕ} (r : Bool) (s : Fin n) :
    (List.ofFn fun v : Fin 7 => edgeAt (n := n) (m := m) r
      ⟨2 + (v.val + 7 * s.val), by have := s.isLt; have := v.isLt; omega⟩).flatten =
      gadgetEdges r (2 + 7 * s.val) 0 := by
  simp only [edgeAt_left]
  cases r <;> simp [List.ofFn_succ, gadgetParent, gadgetEdges] <;> omega

private theorem edgeAt_junction {n m : ℕ} (r : Bool) (j : Fin m) (v : Fin 2)
    (h : 2 + (n * 7 + (v.val + (2 + 3 * 7) * j.val)) < 2 + (n * 7 + m * (2 + 3 * 7))) :
    edgeAt (n := n) (m := m) r ⟨2 + (n * 7 + (v.val + (2 + 3 * 7) * j.val)), h⟩ =
      [(2 + (n * 7 + (v.val + (2 + 3 * 7) * j.val)),
        if v = 0 then 0 else 2 + (n * 7 + (0 + (2 + 3 * 7) * j.val)))] := by
  unfold edgeAt
  rw [ite_eq_right (by simp), vi_symm_junction]
  by_cases hv : v = 0
  · simp only [vertexParent, ite_eq_left hv]; rfl
  · simp only [vertexParent, ite_eq_right hv]; rfl

private theorem edgeAt_right {n m : ℕ} (r : Bool) (j : Fin m) (i : Fin 3) (v : Fin 7)
    (h : 2 + (n * 7 + ((2 + (v.val + 7 * i.val)) + (2 + 3 * 7) * j.val)) <
      2 + (n * 7 + m * (2 + 3 * 7))) :
    edgeAt (n := n) (m := m) r
      ⟨2 + (n * 7 + ((2 + (v.val + 7 * i.val)) + (2 + 3 * 7) * j.val)), h⟩ =
      [(2 + (n * 7 + ((2 + (v.val + 7 * i.val)) + (2 + 3 * 7) * j.val)),
        if v = 0 then 2 + (n * 7 + (0 + (2 + 3 * 7) * j.val)) else
          2 + (n * 7 + ((2 + ((gadgetParent (!r) v).val + 7 * i.val)) +
            (2 + 3 * 7) * j.val)))] := by
  unfold edgeAt
  rw [ite_eq_right (by simp), vi_symm_right]
  by_cases hv : v = 0
  · simp only [vertexParent, ite_eq_left hv]; rfl
  · simp only [vertexParent, ite_eq_right hv]; rfl

private theorem block_edges {n m : ℕ} (r : Bool) (j : Fin m) :
    (List.ofFn fun k : Fin (2 + 3 * 7) => edgeAt (n := n) (m := m) r
      ⟨2 + (n * 7 + (k.val + (2 + 3 * 7) * j.val)), by
        have := j.isLt; have := k.isLt; omega⟩).flatten =
      blockEdges (!r) (2 + (n * 7 + 23 * j.val)) := by
  rw [ofFn_block]
  have e0 := edgeAt_junction (n := n) r j 0 (by have := j.isLt; simp; omega)
  have e1 := edgeAt_junction (n := n) r j 1 (by have := j.isLt; simp; omega)
  simp only [Fin.val_zero, Fin.val_one] at e0 e1
  simp only [Fin.val_zero, Fin.val_one, e0, e1, edgeAt_right]
  cases r <;> simp [List.ofFn_succ, blockEdges, gadgetEdges, gadgetParent] <;> omega

/-- **The parent edges of a unit-marker tree in vertex order**, for any triple map.

Source: derived here. -/
theorem unitMarkerTree_edges {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (r : Bool) :
    (unitMarkerTree triple r).2 = edgeSeq r n m := by
  rw [tree_edges_eq, ofFn_vertex, List.flatten_append, List.flatten_append]
  have h0 : edgeAt (n := n) (m := m) r ⟨0, by omega⟩ = [] := rfl
  have h1 : edgeAt (n := n) (m := m) r ⟨1, by omega⟩ = [(1, 0)] := rfl
  rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, h0, h1, List.flatten_flatten,
    List.flatten_flatten, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, left_edges, block_edges]
  rw [ofFn_range_flatten (F := fun s => gadgetEdges r (2 + 7 * s) 0),
    ofFn_range_flatten (F := fun j => blockEdges (!r) (2 + (n * 7 + 23 * j)))]
  rfl


/-! ### The whole positive output -/

private theorem bitEncode_listNat (l : List ℕ) : bitEncode l = natFrames l := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [natFrames, List.flatMap, List.map_map, Function.comp_def]

private theorem bitEncode_edges (l : List (ℕ × ℕ)) : bitEncode l = edgeFrames l := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [edgeFrames, List.flatMap, List.map_map, Function.comp_def]
  rfl

/-- **The positive output of the marker reduction in reading order.** For a well-formed instance,
the canonical code of `markerInput q (tripleAt i hw)` is `outWord (3q) rows q`: the labels and
edges of both trees in vertex order and the threshold field exactly as `markerInput` writes it.

Source: derived here. -/
theorem markerInput_bitEncode (i : ExactCoverBy3Sets.ExactCoverBy3SetsInstance)
    (hw : ExactCoverBy3Sets.WellFormed i) :
    bitEncode (markerInput i.1 (ExactCoverBy3Sets.tripleAt i hw)) = outWord (3 * i.1) i.2 i.1 := by
  change delimit (delimit (bitEncode (vertexLabels (ExactCoverBy3Sets.tripleAt i hw))) ++
      bitEncode (unitMarkerTree (ExactCoverBy3Sets.tripleAt i hw) false).2) ++
    (delimit (delimit (bitEncode (vertexLabels (ExactCoverBy3Sets.tripleAt i hw))) ++
      bitEncode (unitMarkerTree (ExactCoverBy3Sets.tripleAt i hw) true).2) ++
    (delimit [false] ++ encodeNat (2 * (2 * (3 * i.2.length - 3 * i.1) + i.1)))) = _
  rw [vertexLabels_tripleAt, unitMarkerTree_edges, unitMarkerTree_edges, bitEncode_listNat,
    bitEncode_edges, bitEncode_edges]
  rfl

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker.Emit
