/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsUnitMarkerTree
public import Domains.Biology.Phylogenetics.RobinsonFouldsParentLeaves
public import Domains.Biology.Phylogenetics.RobinsonFouldsParentSides
import Mathlib.Tactic.FinCases

/-!
# The designated leaves of the indexed unit-marker trees

The two trees have the same designated leaf locations. Their parent tables differ
only at the attachment of the four leaves within each gadget. This file connects
those typed leaves to the degree-one vertices required by the original RF input.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

/-- **The gadget leaf index.** The leaves occupy positions three through six in a gadget.

Source: derived here. -/
def gadgetLeaf (k : Fin 4) : Fin 7 := ⟨k.val + 3, by omega⟩

/-- **Identify a leaf with its vertex in the indexed tree.**

Source: derived here. -/
def leafVertex {n m : ℕ} : LeafId n m → Vertex n m
  | .inl _ => .inl 1
  | .inr (.inl j) => .inr (.inr (j, .inl 1))
  | .inr (.inr (.inl s, k)) => .inr (.inl (s, gadgetLeaf k))
  | .inr (.inr (.inr (j, i), k)) => .inr (.inr (j, .inr (i, gadgetLeaf k)))

private theorem gadgetLeaf_injective : Function.Injective gadgetLeaf := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  change a.val + 3 = b.val + 3 at he
  omega

/-- **Distinct leaves occupy distinct vertices.**

Source: derived here. -/
theorem leafVertex_injective {n m : ℕ} : Function.Injective (leafVertex (n := n) (m := m)) := by
  rintro (a | j | ⟨s | ⟨j, i⟩, k⟩) (b | t | ⟨u | ⟨l, r⟩, p⟩) h <;>
    simp_all [leafVertex, gadgetLeaf_injective.eq_iff]

private theorem gadgetParent_val_le (b : Bool) (v : Fin 7) : (gadgetParent b v).val ≤ 2 := by
  exact (by decide : ∀ b : Bool, ∀ v : Fin 7, (gadgetParent b v).val ≤ 2) b v

private theorem gadgetParent_ne_leaf (b : Bool) (z : Fin 7) (r : Fin 4) :
    gadgetParent b z ≠ gadgetLeaf r := by
  intro he
  have hv := gadgetParent_val_le b z
  rw [he] at hv
  change r.val + 3 ≤ 2 at hv
  omega

private theorem leafVertex_ne_hub {n m : ℕ} (x : LeafId n m) : leafVertex x ≠ hub := by
  rcases x with u | j | ⟨s | ⟨j, i⟩, k⟩ <;> simp [leafVertex, hub]

private theorem not_parent_leafVertex {n m : ℕ} (b : Bool) (x : LeafId n m) (v : Vertex n m) :
    vertexParent b v ≠ leafVertex x := by
  rcases v with u | ⟨s, z⟩ | ⟨j, z | ⟨i, z⟩⟩
  · exact Ne.symm (leafVertex_ne_hub x)
  · by_cases hz : z = 0
    · simp only [vertexParent, ite_eq_left hz]
      exact Ne.symm (leafVertex_ne_hub x)
    · rcases x with u | a | ⟨t | ⟨a, k⟩, r⟩ <;>
        simp [vertexParent, hz, leafVertex, gadgetParent_ne_leaf]
  · by_cases hz : z = 0
    · simp only [vertexParent, ite_eq_left hz]
      exact Ne.symm (leafVertex_ne_hub x)
    · rcases x with u | a | ⟨t | ⟨a, k⟩, r⟩ <;>
        simp [vertexParent, ite_eq_right hz, junction, leafVertex]
  · by_cases hz : z = 0
    · rcases x with u | a | ⟨t | ⟨a, k⟩, r⟩ <;>
        simp [vertexParent, ite_eq_left hz, junction, leafVertex]
    · rcases x with u | a | ⟨t | ⟨a, k⟩, r⟩ <;>
        simp [vertexParent, hz, leafVertex, gadgetParent_ne_leaf]

/-- **Every designated leaf vertex has degree one.**
The designated vertex of each leaf index has degree one in the input graph.

Source: derived here. -/
theorem leaf_of_vertex {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool)
    (x : LeafId n m) : (graph (unitMarkerTree triple b)).degree
      (vertexToCode triple (leafVertex x)) = 1 := by
  unfold unitMarkerTree
  apply (parentCode_leaf_iff ?_ ((vertexToCode triple).injective.ne (leafVertex_ne_hub x))).mpr
  · rintro ⟨v, _, he⟩
    exact not_parent_leafVertex b x ((vertexToCode triple).symm v)
      ((vertexToCode triple).injective he)
  · intro w hw
    let v := (vertexToCode triple).symm w
    have hne : v ≠ hub := by
      intro hv
      apply hw
      simpa [v] using congrArg (vertexToCode triple) hv
    have he : vertexToCode triple v = w := (vertexToCode triple).apply_symm_apply w
    rw [← he]
    change (vertexIndex n m (vertexParent b ((vertexToCode triple).symm
      (vertexToCode triple v)))).val < (vertexIndex n m v).val
    simpa only [Equiv.symm_apply_apply] using vertexParent_index_lt b v hne

/-- **Embed the designated leaves into the original leaf subtype.**

Source: derived here. -/
def designatedLeaf {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool) :
    LeafId n m ↪ Leaf (unitMarkerTree triple b) where
  toFun x := ⟨vertexToCode triple (leafVertex x), leaf_of_vertex triple b x⟩
  inj' _ _ h := leafVertex_injective ((vertexToCode triple).injective (congrArg Subtype.val h))

/-- **Labels of the designated leaves.** The label agrees with its original element and position,
or with the unique tag of the anchor or marker.

Source: derived here. -/
theorem designatedLeaf_label {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool)
    (x : LeafId n m) :
    leafLabel (unitMarkerTree triple b) (designatedLeaf triple b x) =
      numericLeafLabel (leafTag triple x) := by
  unfold leafLabel designatedLeaf unitMarkerTree parentTreeCode vertexToCode vertexLabels
  rw [List.get_ofFn]
  change vertexLabel triple ((vertexIndex n m).symm (vertexIndex n m (leafVertex x))) = _
  rw [Equiv.symm_apply_apply]
  rcases x with u | j | ⟨s | ⟨j, i⟩, k⟩
  · rfl
  · rfl
  · have hk : 3 ≤ (gadgetLeaf k).val := by change 3 ≤ k.val + 3; omega
    have he : (⟨(gadgetLeaf k).val - 3, by omega⟩ : Fin 4) = k := by
      apply Fin.ext
      change k.val + 3 - 3 = _
      omega
    simp only [leafVertex, vertexLabel, dite_eq_left hk, leafTag, element, he]
  · have hk : 3 ≤ (gadgetLeaf k).val := by change 3 ≤ k.val + 3; omega
    have he : (⟨(gadgetLeaf k).val - 3, by omega⟩ : Fin 4) = k := by
      apply Fin.ext
      change k.val + 3 - 3 = _
      omega
    simp only [leafVertex, vertexLabel, dite_eq_left hk, leafTag, element, he]


private theorem gadgetParent_has_child (b : Bool) (v : Fin 7) (hv : v.val < 3) :
    ∃ z : Fin 7, z ≠ 0 ∧ gadgetParent b z = v :=
  (by decide : ∀ b : Bool, ∀ v : Fin 7, v.val < 3 →
    ∃ z : Fin 7, z ≠ 0 ∧ gadgetParent b z = v) b v hv

private theorem gadget_index_is_leaf {v : Fin 7} (hv : 3 ≤ v.val) : ∃ k, gadgetLeaf k = v := by
  refine ⟨⟨v.val - 3, by omega⟩, Fin.ext ?_⟩
  change v.val - 3 + 3 = v.val
  omega

private theorem parent_other_or_designated {n m : ℕ} (b : Bool) (v : Vertex n m) (hv : v ≠ hub) :
    (∃ x, leafVertex x = v) ∨ ∃ w, w ≠ hub ∧ vertexParent b w = v := by
  rcases v with i | ⟨s, v⟩ | ⟨j, v | ⟨i, v⟩⟩
  · left
    have hi : i ≠ 0 := fun h => hv (congrArg Sum.inl h)
    have h : i = 1 := Fin.ext (by
      have hp : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hmax := i.isLt
      omega)
    exact ⟨anchor, congrArg Sum.inl h.symm⟩
  · by_cases hl : 3 ≤ v.val
    · obtain ⟨k, hk⟩ := gadget_index_is_leaf hl
      exact Or.inl ⟨position (.inl s) k, congrArg (fun a => Sum.inr (Sum.inl (s, a))) hk⟩
    · obtain ⟨z, hn, hz⟩ := gadgetParent_has_child b v (Nat.lt_of_not_ge hl)
      right
      refine ⟨Sum.inr (Sum.inl (s, z)), by simp [hub], ?_⟩
      simp only [vertexParent, ite_eq_right hn, hz]
  · by_cases h : v = 0
    · subst v
      right
      refine ⟨leafVertex (marker j), leafVertex_ne_hub (marker j), ?_⟩
      rfl
    · left
      have h' : v = 1 := Fin.ext (by
        have hn : v.val ≠ 0 := fun hz => h (Fin.ext hz)
        have hmax := v.isLt
        omega)
      exact ⟨marker j, congrArg (fun k : Fin 2 =>
        (Sum.inr (Sum.inr (j, Sum.inl k)) : Vertex n m)) h'.symm⟩
  · by_cases hl : 3 ≤ v.val
    · obtain ⟨k, hk⟩ := gadget_index_is_leaf hl
      exact Or.inl ⟨position (.inr (j, i)) k,
        congrArg (fun a : Fin 7 => (Sum.inr (Sum.inr (j, Sum.inr (i, a))) : Vertex n m)) hk⟩
    · obtain ⟨z, hn, hz⟩ := gadgetParent_has_child (!b) v (Nat.lt_of_not_ge hl)
      right
      refine ⟨Sum.inr (Sum.inr (j, .inr (i, z))), by simp [hub], ?_⟩
      simp only [vertexParent, ite_eq_right hn, hz]

private theorem encodedParent_lower {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool)
    (v : Fin (vertexLabels triple).length) (hv : v ≠ vertexToCode triple hub) :
    (vertexToCode triple (vertexParent b ((vertexToCode triple).symm v))).val < v.val := by
  let x := (vertexToCode triple).symm v
  have hx : x ≠ hub := fun h => hv (by simpa [x] using congrArg (vertexToCode triple) h)
  have he : vertexToCode triple x = v := (vertexToCode triple).apply_symm_apply v
  rw [← he]
  change (vertexIndex n m (vertexParent b ((vertexToCode triple).symm
    (vertexToCode triple x)))).val < (vertexIndex n m x).val
  simpa only [Equiv.symm_apply_apply] using vertexParent_index_lt b x hx

/-- **The designated leaves are all the leaves.** A nonempty left side gives the hub a
second child in addition to the anchor. Every other vertex not designated has a child.

Source: derived here. -/
theorem designatedLeaf_surjective {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool)
    (hn : 0 < n) : Function.Surjective (designatedLeaf triple b) := by
  intro l
  let c := vertexToCode triple
  let v := c.symm l.1
  have hv : c v = l.1 := c.apply_symm_apply _
  have hd : (graph (unitMarkerTree triple b)).degree (c v) = 1 := hv.symm ▸ l.2
  have hl := encodedParent_lower triple b
  have hnr : v ≠ hub := by
    intro hr
    rw [hr] at hd
    let u : Vertex n m := .inl 1
    let w : Vertex n m := .inr (.inl (⟨0, hn⟩, 0))
    have hu : u ≠ hub := by simp [u, hub]
    have hw : w ≠ hub := by simp [w, hub]
    have hne : u ≠ w := by simp [u, w]
    exact (parentCode_root_not_leaf hl (c.injective.ne hu) (c.injective.ne hw)
      (by simp [c, u, vertexParent]) (by simp [c, w, vertexParent]) (c.injective.ne hne)) hd
  rcases parent_other_or_designated b v hnr with ⟨x, hx⟩ | ⟨w, hw, hp⟩
  · refine ⟨x, Subtype.ext ?_⟩
    exact (congrArg c hx).trans hv
  · have hh := (parentCode_leaf_iff hl (c.injective.ne hnr)).mp hd
    exact (hh ⟨c w, c.injective.ne hw, by
      simp only [c, Equiv.symm_apply_apply, hp]⟩).elim

/-- **Identify the degree-one leaves of the indexed tree with their typed identities.**

Source: derived here. -/
noncomputable def leafEquiv {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool) (hn : 0 < n) :
    LeafId n m ≃ Leaf (unitMarkerTree triple b) :=
  Equiv.ofBijective (designatedLeaf triple b) ⟨(designatedLeaf triple b).injective,
    designatedLeaf_surjective triple b hn⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
