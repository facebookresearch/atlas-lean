/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostReductionDegrees
import Mathlib.Data.Finset.Prod

/-!
# Ordered enumerations for the reduction graph

The names of vertices and edges are dense positions in explicit lists, with ring names first
and apex names afterward. The proof of the numbering equivalence uses the actual index scan
rather than a classical enumeration of a finite type. Parallel edges occur at distinct positions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- A list containing each element of a type exactly once, in a specified order. -/
structure OrderedEnumeration (α : Type*) where
  /-- The actual ordered list used for numbering. -/
  entries : List α
  /-- Distinct names have distinct positions. -/
  nodup : entries.Nodup
  /-- Every element has a position. -/
  complete : ∀ a, a ∈ entries

namespace OrderedEnumeration

variable {α β : Type*}

/-- Densely number the elements in the order of the list. -/
def numbering [DecidableEq α] (A : OrderedEnumeration α) : α ≃ Fin A.entries.length where
  toFun a := ⟨A.entries.idxOf a, List.idxOf_lt_length_of_mem (A.complete a)⟩
  invFun := A.entries.get
  left_inv a := List.getElem_idxOf (List.idxOf_lt_length_of_mem (A.complete a))
  right_inv i := by
    apply A.nodup.injective_get
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (A.complete (A.entries.get i)))

/-- Enumerate `Fin n` in increasing order. -/
def fin (n : ℕ) : OrderedEnumeration (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange _, List.mem_finRange⟩

/-- Enumerate the Boolean values in the order false then true. -/
def bool : OrderedEnumeration Bool := ⟨[false, true], by decide, by decide⟩

/-- Ordinal sum: all left entries, followed by all right entries. -/
def sum (A : OrderedEnumeration α) (B : OrderedEnumeration β) : OrderedEnumeration (α ⊕ β) where
  entries := (A.entries.map Sum.inl) ++ (B.entries.map Sum.inr)
  nodup := by
    rw [List.nodup_append]
    refine ⟨A.nodup.map Sum.inl_injective, B.nodup.map Sum.inr_injective, ?_⟩
    intro a ha b hb h
    obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', -, rfl⟩ := List.mem_map.mp hb
    exact Sum.inl_ne_inr h
  complete := by
    rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, A.complete a, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, B.complete b, rfl⟩)

/-- Lexicographic product in the two given orders. -/
def prod (A : OrderedEnumeration α) (B : OrderedEnumeration β) : OrderedEnumeration (α × β) :=
  ⟨A.entries.product B.entries, A.nodup.product B.nodup,
    fun p => List.mem_product.mpr ⟨A.complete p.1, B.complete p.2⟩⟩

/-- Dependent sum, taking each fiber in full before proceeding to the next index. -/
def sigma {β : α → Type*} (A : OrderedEnumeration α) (B : ∀ a, OrderedEnumeration (β a)) :
    OrderedEnumeration (Sigma β) where
  entries := A.entries.flatMap (fun a => (B a).entries.map (Sigma.mk a))
  nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      exact (B a).nodup.map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    · apply List.Pairwise.imp _ A.nodup
      intro a b hne x hx hy
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, -, he⟩ := List.mem_map.mp hy
      exact hne (congrArg Sigma.fst he.symm)
  complete p := List.mem_flatMap.mpr ⟨p.1, A.complete p.1,
    List.mem_map.mpr ⟨p.2, (B p.1).complete p.2, rfl⟩⟩

/-- Keep exactly the elements satisfying the predicate, without changing their relative order. -/
def filter (A : OrderedEnumeration α) (P : α → Prop) [DecidablePred P] :
    OrderedEnumeration {a // P a} where
  entries := A.entries.filterMap (fun a => if h : P a then some ⟨a, h⟩ else none)
  nodup := by
    apply List.Nodup.filterMap _ A.nodup
    intro a b x hax hbx
    have hval (y : α) (hy : x ∈ (if h : P y then some ⟨y, h⟩ else none)) : x.val = y := by
      split at hy
      · exact congrArg Subtype.val (Option.mem_some_iff.mp hy).symm
      · exact (Option.not_mem_none x hy).elim
    exact (hval a hax).symm.trans (hval b hbx)
  complete x := List.mem_filterMap.mpr ⟨x.val, A.complete x.val, dite_eq_left x.prop⟩

end OrderedEnumeration

namespace ClausePreparation.TriangleFormula

open OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- The used variables, retaining the already chosen order of the compact variable labels. -/
def usedVariableEnumeration : OrderedEnumeration φ.UsedVariable :=
  ⟨φ.usedVariables, φ.usedVariables_nodup, φ.mem_usedVariables⟩

/-- Order the junction vertices first, then the two terminals at each position. -/
def ringVertexEnumeration (m : ℕ) : OrderedEnumeration (JunctionRingVertex m) :=
  (fin m).sum ((fin m).prod bool)

/-- Order the parallel rails first, then the two terminal edges at each position. -/
def ringEdgeEnumeration (m : ℕ) : OrderedEnumeration (JunctionRingEdge m) :=
  ((fin m).prod (fin 3)).sum ((fin m).prod bool)

/-- Order the retained representatives of the switch layers by layer and wire. -/
def layerEnumeration : OrderedEnumeration φ.apexNetwork.LayerVertex :=
  ((fin φ.apexNetwork.schedule.length).prod (fin φ.apexPorts.length)).filter
    (fun p => p.2 ≠ (φ.apexNetwork.schedule.get p.1).2)

/-- Order the graph vertices by variable and ring position; then by input, layer, and output. -/
def reductionVertices : OrderedEnumeration φ.ReductionVertex :=
  (φ.usedVariableEnumeration.sigma (fun v => ringVertexEnumeration (φ.ringSize v))).sum
    ((fin φ.apexPorts.length).sum (φ.layerEnumeration.sum (fin φ.apexPorts.length)))

/-- Order the graph edges by variable and ring position; then by clause, wire gap, spoke, and
cap. The three parallel rails of a join have separate positions. -/
def reductionEdges : OrderedEnumeration φ.ReductionEdge :=
  (φ.usedVariableEnumeration.sigma (fun v => ringEdgeEnumeration (φ.ringSize v))).sum
    (((fin φ.length).prod (fin 3)).sum
      (((fin (φ.apexNetwork.schedule.length + 1)).prod (fin φ.apexPorts.length)).sum
        ((fin φ.apexPorts.length).sum (fin (φ.apexPorts.length / 2)))))

end ClausePreparation.TriangleFormula

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
