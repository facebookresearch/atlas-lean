/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.NodupEquivFin

/-!
# Duplicate-free lists used to number data for an encoder

An encoder often has to emit a list in a specified order as well as compute the position of
an individual entry. Keeping the list gives both the exact loop order and its length without
reconstructing the list from the numbering or deduplicating intermediate enumerations. The
numbering itself uses Mathlib's `List.Nodup.getEquivOfForallMemList`.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

/-- **Ordered enumeration of a finite type.**
A list containing each element of a type exactly once in the specified emission order.

Source: introduced here. -/
structure OrderedEnumeration (α : Type*) where
  /-- The actual ordered list used by the encoder. -/
  entries : List α
  /-- Distinct names have distinct positions. -/
  nodup : entries.Nodup
  /-- Every element has a position. -/
  complete : ∀ a, a ∈ entries

namespace OrderedEnumeration

variable {α β : Type*}

/-- **An ordered enumeration gives a canonical numbering.**
Densely number the elements in the order of the list.

Source: introduced here. -/
def numbering [DecidableEq α] (A : OrderedEnumeration α) : α ≃ Fin A.entries.length :=
  (A.nodup.getEquivOfForallMemList A.entries A.complete).symm

/- Switching to the library equivalence does not change the integer sent to the encoder. -/
theorem numbering_val [DecidableEq α] (A : OrderedEnumeration α) (a : α) :
    (A.numbering a).val = A.entries.idxOf a := rfl

/- The encoding still recovers an entry by its exact list position. -/
theorem numbering_symm_apply [DecidableEq α] (A : OrderedEnumeration α)
    (i : Fin A.entries.length) : A.numbering.symm i = A.entries.get i := rfl

/- Enumerate `Fin n` in increasing order. -/
def fin (n : ℕ) : OrderedEnumeration (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange _, List.mem_finRange⟩

/- Enumerate the Boolean values in the order false then true. -/
def bool : OrderedEnumeration Bool := ⟨[false, true], by decide, by decide⟩

/-- **Ordered enumeration of a disjoint sum.**
Ordinal sum: all left entries, followed by all right entries.

Source: introduced here. -/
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

/-- **Ordered enumeration of a product.**
Lexicographic product in the two given orders.

Source: introduced here. -/
def prod (A : OrderedEnumeration α) (B : OrderedEnumeration β) : OrderedEnumeration (α × β) :=
  ⟨A.entries.product B.entries, A.nodup.product B.nodup,
    fun p => List.mem_product.mpr ⟨A.complete p.1, B.complete p.2⟩⟩

/-- **Ordered enumeration of a dependent sum.**
Dependent sum, taking each fiber in full before proceeding to the next index.

Source: introduced here. -/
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

/-- **Ordered enumeration of a subtype.**
Keep exactly the elements satisfying the predicate without changing their relative order.

Source: introduced here. -/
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

end Cslib.Complexity.PolynomialEncoding
