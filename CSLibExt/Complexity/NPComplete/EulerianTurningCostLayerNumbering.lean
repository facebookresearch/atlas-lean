/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRetainedWireRank

/-!
# The position of a retained interior switch vertex

Enumerate the retained wires separately for each layer, in their original order. A vertex at
layer `k` has `k` full retained rows before it. Within its own row, use the single-deletion rank.
These are exact positions in the graph's ordered enumeration, not just bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.SwitchNetwork

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {q : ℕ} (S : SwitchNetwork q)

/-- The canonical list of all retained representatives at a layer. -/
def retainedLayerRow (k : Fin S.schedule.length) : List S.LayerVertex :=
  (List.finRange q).filterMap fun w => if h : w ≠ (S.schedule.get k).2 then
    some ⟨(k, w), h⟩ else none

/-- An interior label is in exactly the layer row specified by its first coordinate. -/
theorem mem_retainedLayerRow (k : Fin S.schedule.length) (p : S.LayerVertex) :
    p ∈ S.retainedLayerRow k ↔ p.val.1 = k := by
  constructor
  · intro hp
    obtain ⟨w, _, h⟩ := List.mem_filterMap.mp hp
    split at h
    · exact congrArg (fun x : S.LayerVertex => x.val.1) (Option.some.inj h).symm
    · cases h
  · intro hp
    rcases p with ⟨⟨j, w⟩, hw⟩
    change j = k at hp
    subst j
    exact List.mem_filterMap.mpr ⟨w, List.mem_finRange w, dite_eq_left hw⟩

/-- The retained representatives preserve exactly the single-deletion wire order. -/
theorem retainedLayerRow_wires (k : Fin S.schedule.length) :
    (S.retainedLayerRow k).map (fun p => p.val.2) = retainedWires (S.schedule.get k).2 := by
  unfold retainedLayerRow retainedWires
  generalize List.finRange q = ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : w ≠ (S.schedule.get k).2
    · have hp : decide (w ≠ (S.schedule.get k).2) = true := decide_eq_true hw
      simp only [List.filterMap_cons, dite_eq_left hw, List.filter_cons, hp, ite_true,
        List.map_cons, ih]
    · have hn : decide (w ≠ (S.schedule.get k).2) = false := decide_eq_false hw
      simp only [List.filterMap_cons, dite_eq_right hw, List.filter_cons, hn,
        Bool.false_eq_true, ite_false, ih]

/-- The global layer enumeration is the ordered concatenation of its rows. -/
theorem orderedLayerVertices_entries : S.orderedLayerVertices.entries =
    (List.finRange S.schedule.length).flatMap S.retainedLayerRow := by
  change (((List.finRange S.schedule.length).flatMap fun k =>
    (List.finRange q).map (fun w => (k, w))).filterMap
      (fun p => if h : p.2 ≠ (S.schedule.get p.1).2 then
        some (⟨p, h⟩ : S.LayerVertex) else none)) = _
  rw [List.filterMap_flatMap]
  apply List.flatMap_congr
  intro k _
  rw [List.filterMap_map]
  rfl

private theorem idxOf_map_of_fiber {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (xs : List α) (a : α) (h : ∀ x ∈ xs, f x = f a → x = a) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = a
    · subst x; simp
    · have hn : f x ≠ f a := fun he => hx (h _ List.mem_cons_self he)
      rw [List.map_cons, List.idxOf_cons_ne _ hn, List.idxOf_cons_ne _ hx,
        ih (fun x hx' he => h _ (List.mem_cons_of_mem _ hx') he)]

private theorem idxOf_retained_rows [BEq S.LayerVertex] [LawfulBEq S.LayerVertex]
    (layers : List (Fin S.schedule.length)) (p : S.LayerVertex)
    (hp : p.val.1 ∈ layers) :
    (layers.flatMap S.retainedLayerRow).idxOf p =
      layers.idxOf p.val.1 * (q - 1) + (S.retainedLayerRow p.val.1).idxOf p := by
  induction layers with
  | nil => exact (List.not_mem_nil hp).elim
  | cons k layers ih =>
    rw [List.flatMap_cons]
    by_cases h : k = p.val.1
    · subst k
      rw [List.idxOf_cons_self, Nat.zero_mul, Nat.zero_add,
        List.idxOf_append_of_mem ((S.mem_retainedLayerRow _ p).mpr rfl)]
    · have he : p ∉ S.retainedLayerRow k := fun he => h ((S.mem_retainedLayerRow _ _).mp he).symm
      rw [List.idxOf_append_of_notMem he, ih (List.mem_of_ne_of_mem (Ne.symm h) hp),
        List.idxOf_cons_ne _ h, Nat.succ_mul]
      have hr : (S.retainedLayerRow k).length = q - 1 := by
        have hh := congrArg List.length (S.retainedLayerRow_wires k)
        simpa only [List.length_map, retainedWires, length_filter_finRange_ne] using hh
      rw [hr]
      ac_rfl

/-- The exact ordinal of an interior vertex is the layer prefix plus its single-deletion rank. -/
theorem orderedLayerVertices_numbering (p : S.LayerVertex) :
    (S.orderedLayerVertices.numbering p).val = p.val.1.val * (q - 1) +
      retainedWireRank (S.schedule.get p.val.1).2.val p.val.2.val := by
  rw [numbering_val]
  let : BEq S.LayerVertex := @instBEqOfDecidableEq S.LayerVertex _
  change S.orderedLayerVertices.entries.idxOf p = _
  rw [S.orderedLayerVertices_entries, S.idxOf_retained_rows _ p (List.mem_finRange _),
    List.idxOf_finRange]
  have h := idxOf_map_of_fiber (fun v : S.LayerVertex => v.val.2) (S.retainedLayerRow p.val.1) p
    (fun x hx he => Subtype.ext (Prod.ext ((S.mem_retainedLayerRow _ _).mp hx) he))
  rw [S.retainedLayerRow_wires] at h
  rw [← h, idxOf_retainedWires _ _ p.prop]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.SwitchNetwork
