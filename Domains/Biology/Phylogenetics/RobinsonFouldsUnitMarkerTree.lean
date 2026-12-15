/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerClades
public import Domains.Biology.Phylogenetics.RobinsonFouldsParentCode
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The explicitly indexed unit-marker trees

A left occurrence has seven vertices. A triple branch has its junction, its
unique marker leaf, and three seven-vertex occurrences. Every parent precedes
its children in the numbering. This produces the exact input format of the RF
decision problem rather than a different distance on abstract tree types.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

-- A branch has a junction, a marker leaf, and three binary four-leaf gadgets.
abbrev TripleBlock := Fin 2 ⊕ (Fin 3 × Fin 7)

-- The initial hub and anchor, the left gadgets, and the triple branches.
abbrev Vertex (n m : ℕ) := Fin 2 ⊕ ((Fin n × Fin 7) ⊕ (Fin m × TripleBlock))

-- Number the vertices of a triple block so every parent precedes its children.
def blockIndex : TripleBlock ≃ Fin (2 + 3 * 7) :=
  (Equiv.sumCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finSumFinEquiv

-- Number every vertex in the displayed construction order.
def vertexIndex (n m : ℕ) : Vertex n m ≃ Fin (2 + (n * 7 + m * (2 + 3 * 7))) :=
  let left : Fin n × Fin 7 ≃ Fin (n * 7) := finProdFinEquiv
  let right : Fin m × TripleBlock ≃ Fin (m * (2 + 3 * 7)) :=
    (Equiv.prodCongr (Equiv.refl (Fin m)) blockIndex).trans finProdFinEquiv
  (Equiv.sumCongr (Equiv.refl (Fin 2)) ((Equiv.sumCongr left right).trans finSumFinEquiv)).trans
    finSumFinEquiv

private theorem index_initial {n m : ℕ} (i : Fin 2) :
    (vertexIndex n m (.inl i)).val = i.val := rfl

private theorem index_left {n m : ℕ} (s : Fin n) (v : Fin 7) :
    (vertexIndex n m (.inr (.inl (s, v)))).val = 2 + (v.val + 7 * s.val) := rfl

private theorem index_junction {n m : ℕ} (j : Fin m) (v : Fin 2) :
    (vertexIndex n m (.inr (.inr (j, .inl v)))).val =
      2 + (n * 7 + (v.val + (2 + 3 * 7) * j.val)) := rfl

private theorem index_right {n m : ℕ} (j : Fin m) (i : Fin 3) (v : Fin 7) :
    (vertexIndex n m (.inr (.inr (j, .inr (i, v))))).val =
      2 + (n * 7 + ((2 + (v.val + 7 * i.val)) + (2 + 3 * 7) * j.val)) := rfl

-- The hub of both trees.
def hub {n m : ℕ} : Vertex n m := .inl 0

-- The internal vertex that attaches triple `j` to the hub.
def junction {n m : ℕ} (j : Fin m) : Vertex n m := .inr (.inr (j, .inl 0))

-- The parent inside a four-leaf binary gadget. Index 0 is its root, and 1 and 2 are the two
-- cherry parents. Changing `crossed` changes only the attachments of the leaves.
def gadgetParent (crossed : Bool) (v : Fin 7) : Fin 7 :=
  if v.val ≤ 2 then 0
  else if crossed then
    if v.val = 3 ∨ v.val = 5 then 1 else 2
  else
    if v.val = 3 ∨ v.val = 4 then 1 else 2

private theorem gadgetParent_lower (crossed : Bool) (v : Fin 7) (hv : v ≠ 0) :
    (gadgetParent crossed v).val < v.val := by
  have hp : 0 < v.val := Nat.pos_of_ne_zero fun he => hv (Fin.ext he)
  unfold gadgetParent
  split
  · exact hp
  · cases crossed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> omega

/-- **The parent tables for both four-leaf gadget patterns.**
Parent table of either tree. If `reverse` is false, left gadgets are straight and
right gadgets crossed; the other tree interchanges the two patterns.

Source: introduced here. -/
def vertexParent {n m : ℕ} (reverse : Bool) : Vertex n m → Vertex n m
  | .inl _ => hub
  | .inr (.inl (s, v)) =>
    if v = 0 then hub else .inr (.inl (s, gadgetParent reverse v))
  | .inr (.inr (j, .inl k)) => if k = 0 then hub else junction j
  | .inr (.inr (j, .inr (i, v))) =>
    if v = 0 then junction j else .inr (.inr (j, .inr (i, gadgetParent (!reverse) v)))

/-- **Every nonhub vertex has a smaller-numbered parent.**
Every parent other than the hub's own parent has a strictly smaller vertex index.

Source: derived here. -/
theorem vertexParent_index_lt {n m : ℕ} (reverse : Bool)
    (x : Vertex n m) (hx : x ≠ hub) :
    (vertexIndex n m (vertexParent reverse x)).val < (vertexIndex n m x).val := by
  rcases x with i | ⟨s, v⟩ | ⟨j, k⟩
  · have hp : 0 < i.val := Nat.pos_of_ne_zero fun hi => hx (congrArg Sum.inl (Fin.ext hi))
    simpa only [vertexParent, hub, index_initial, Fin.val_zero] using hp
  · by_cases h : v = 0
    · simp only [vertexParent, ite_eq_left h, hub, index_initial, index_left, Fin.val_zero]
      omega
    · have hp := gadgetParent_lower reverse v h
      simp only [vertexParent, ite_eq_right h, index_left]
      omega
  · rcases k with v | ⟨i, v⟩
    · by_cases h : v = 0
      · simp only [vertexParent, ite_eq_left h, hub, index_initial, index_junction, Fin.val_zero]
        omega
      · have hp : 0 < v.val := Nat.pos_of_ne_zero fun he => h (Fin.ext he)
        simp only [vertexParent, ite_eq_right h, junction, index_junction, Fin.val_zero]
        omega
    · by_cases h : v = 0
      · simp only [vertexParent, ite_eq_left h, junction, index_junction, index_right, Fin.val_zero]
        omega
      · have hp := gadgetParent_lower (!reverse) v h
        simp only [vertexParent, ite_eq_right h, index_right]
        omega

-- Use disjoint ranges for the anchor, branch markers, and four labels per element.
def numericLeafLabel {n m : ℕ} : LeafLabel n m → ℕ
  | .inl _ => 0
  | .inr (.inl j) => j.val + 1
  | .inr (.inr (s, k)) => m + 1 + (4 * s.val + k.val)

/-- **The numerical encoding distinguishes all intended leaf labels.**
Numeric leaf labels do not identify labels from distinct element/position pairs or markers.

Source: derived here. -/
theorem numericLeafLabel_injective {n m : ℕ} :
    Function.Injective (numericLeafLabel (n := n) (m := m)) := by
  rintro (u | j | ⟨s, k⟩) (w | l | ⟨t, r⟩) h
  · cases u
    cases w
    rfl
  · simp [numericLeafLabel] at h
  · simp only [numericLeafLabel] at h
    omega
  · simp [numericLeafLabel] at h
  · simp only [numericLeafLabel] at h
    have he : j = l := Fin.ext (by omega)
    rw [he]
  · simp only [numericLeafLabel] at h
    omega
  · simp only [numericLeafLabel] at h
    omega
  · simp only [numericLeafLabel] at h
    omega
  · simp only [numericLeafLabel] at h
    have he : s = t := Fin.ext (by omega)
    have hk : k = r := Fin.ext (by omega)
    rw [he, hk]

-- Assign actual leaf labels at the leaves. Internal vertex labels are ignored by `leafLabel`.
def vertexLabel {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) : Vertex n m → ℕ
  | .inl _ => 0
  | .inr (.inl (s, v)) =>
    if h : 3 ≤ v.val then numericLeafLabel (m := m) (.inr (.inr (s, ⟨v.val - 3, by omega⟩)))
    else 0
  | .inr (.inr (j, .inl k)) => if k = 0 then 0 else numericLeafLabel (n := n) (.inr (.inl j))
  | .inr (.inr (j, .inr (i, v))) =>
    if h : 3 ≤ v.val then
      numericLeafLabel (m := m) (.inr (.inr (triple j i, ⟨v.val - 3, by omega⟩)))
    else 0

-- The vertex-label list is written in vertex index order.
def vertexLabels {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) : List ℕ :=
  List.ofFn (vertexLabel triple ∘ (vertexIndex n m).symm)

-- View a typed vertex as an index into the exactly sized vertex-label list.
def vertexToCode {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) :
    Vertex n m ≃ Fin (vertexLabels triple).length :=
  (vertexIndex n m).trans (finCongr (by simp [vertexLabels]))

/-- **The unit-marker trees in the original explicit graph encoding.**
The explicit tree input, with no changes to the canonical graph or leaf definitions.

Source: introduced here. -/
abbrev unitMarkerTree {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (reverse : Bool) : TreeCode :=
  parentTreeCode (vertexLabels triple) (vertexToCode triple hub) fun v =>
    vertexToCode triple (vertexParent reverse ((vertexToCode triple).symm v))

/-- **Both unit-marker constructions give well-formed trees.**
The construction writes a well-formed tree for each of the two patterns.

Source: derived here. -/
theorem unitMarkerTree_wellFormed {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (reverse : Bool) :
    WellFormed (unitMarkerTree triple reverse) := by
  unfold unitMarkerTree
  apply parentTreeCode_wellFormed
  intro v hv
  let u := (vertexToCode triple).symm v
  have hu : u ≠ hub := by
    intro h
    apply hv
    have h' := congrArg (vertexToCode triple) h
    simpa [u] using h'
  have hp := vertexParent_index_lt reverse u hu
  have hv' : vertexToCode triple u = v := (vertexToCode triple).apply_symm_apply v
  rw [← hv']
  change (vertexIndex n m (vertexParent reverse ((vertexToCode triple).symm
    (vertexToCode triple u)))).val < (vertexIndex n m u).val
  simpa only [Equiv.symm_apply_apply] using hp

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
