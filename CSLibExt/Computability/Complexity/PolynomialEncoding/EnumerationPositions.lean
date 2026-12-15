/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.OrderedEnumeration
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange

/-!
# Arithmetic positions in ordered enumerations

The positions of a sum and a lexicographic product can be computed from the sizes and positions
of their factors. For a dependent sum, count the lengths of the preceding fibers. This avoids
materializing a list of all the objects just to number one of its elements.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {α β : Type*}

private theorem idx_map [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst x
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun he => h (hf he)), List.idxOf_cons_ne _ h, ih]

/-- The increasing enumeration of a finite interval has the expected positions. -/
@[simp] theorem fin_numbering_val {n : ℕ} (i : Fin n) : ((fin n).numbering i).val = i.val :=
  List.idxOf_finRange i

/-- The Boolean ordered enumeration numbers false first. -/
@[simp] theorem bool_numbering_val (b : Bool) : (bool.numbering b).val = b.toNat := by
  cases b <;> rfl

/-- The two Boolean labels. -/
@[simp] theorem bool_length : bool.entries.length = 2 := rfl

/-- The increasing finite interval contains every position once. -/
@[simp] theorem fin_length (n : ℕ) : (fin n).entries.length = n := List.length_finRange

/-- The combined number of positions in an ordinal sum. -/
@[simp] theorem sum_length (A : OrderedEnumeration α) (B : OrderedEnumeration β) :
    (A.sum B).entries.length = A.entries.length + B.entries.length := by
  change (A.entries.map (Sum.inl : α → α ⊕ β) ++ B.entries.map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]

/-- The combined number of positions in a lexicographic product. -/
@[simp] theorem prod_length (A : OrderedEnumeration α) (B : OrderedEnumeration β) :
    (A.prod B).entries.length = A.entries.length * B.entries.length :=
  List.length_product _ _

/-- The left-hand entries of the sum keep their original numbering. -/
@[simp] theorem sum_numbering_inl [DecidableEq α] [DecidableEq β]
    (A : OrderedEnumeration α) (B : OrderedEnumeration β) (a : α) :
    ((A.sum B).numbering (.inl a)).val = (A.numbering a).val := by
  rw [numbering_val, numbering_val]
  let : BEq (α ⊕ β) := @instBEqOfDecidableEq (α ⊕ β) _
  change ((A.entries.map (Sum.inl : α → α ⊕ β)) ++ B.entries.map Sum.inr).idxOf
    (Sum.inl a) = A.entries.idxOf a
  rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨a, A.complete a, rfl⟩)]
  exact idx_map Sum.inl Sum.inl_injective _ _

/-- The right-hand positions are shifted by the number of left-hand entries. -/
@[simp] theorem sum_numbering_inr [DecidableEq α] [DecidableEq β]
    (A : OrderedEnumeration α) (B : OrderedEnumeration β) (b : β) :
    ((A.sum B).numbering (.inr b)).val = A.entries.length + (B.numbering b).val := by
  rw [numbering_val, numbering_val]
  let : BEq (α ⊕ β) := @instBEqOfDecidableEq (α ⊕ β) _
  change ((A.entries.map (Sum.inl : α → α ⊕ β)) ++ B.entries.map Sum.inr).idxOf
    (Sum.inr b) = A.entries.length + B.entries.idxOf b
  have h : Sum.inr b ∉ A.entries.map Sum.inl := by
    intro h
    obtain ⟨a, -, h⟩ := List.mem_map.mp h
    exact Sum.inl_ne_inr h
  rw [List.idxOf_append_of_notMem h, List.length_map, idx_map Sum.inr Sum.inr_injective]

private theorem idx_product [DecidableEq α] [DecidableEq β] (as : List α) (bs : List β)
    (a : α) (b : β) (ha : a ∈ as) (hb : b ∈ bs) :
    (as.product bs).idxOf (a, b) = as.idxOf a * bs.length + bs.idxOf b := by
  induction as with
  | nil => exact (List.not_mem_nil ha).elim
  | cons x as ih =>
    have hprod : (x :: as).product bs = bs.map (fun z => (x, z)) ++ as.product bs := rfl
    rw [hprod]
    by_cases hx : x = a
    · subst x
      rw [List.idxOf_cons_self, Nat.zero_mul, Nat.zero_add,
        List.idxOf_append_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)]
      exact idx_map (fun z => (a, z)) (fun _ _ h => congrArg Prod.snd h) _ _
    · have hn : (a, b) ∉ bs.map (fun z => (x, z)) := by
        intro hm
        obtain ⟨_, -, he⟩ := List.mem_map.mp hm
        exact hx (congrArg Prod.fst he)
      rw [List.idxOf_append_of_notMem hn, List.length_map, List.idxOf_cons_ne _ hx,
        ih (List.mem_of_ne_of_mem (Ne.symm hx) ha), Nat.succ_mul]
      ac_rfl

/-- Lexicographic numbering is the first index times the second size, plus the second index. -/
@[simp] theorem prod_numbering_val [DecidableEq α] [DecidableEq β]
    (A : OrderedEnumeration α) (B : OrderedEnumeration β) (a : α) (b : β) :
    ((A.prod B).numbering (a, b)).val =
      (A.numbering a).val * B.entries.length + (B.numbering b).val :=
  idx_product A.entries B.entries a b (A.complete a) (B.complete b)

/-- The size of the prefix of fibers before a particular index in the base list. -/
def fiberOffset {β : α → Type*} [DecidableEq α] (as : List α) (B : ∀ a, OrderedEnumeration (β a))
    (a : α) : ℕ := ((as.take (as.idxOf a)).map fun i => (B i).entries.length).sum

private theorem idx_sigma {β : α → Type*} [DecidableEq α] [∀ a, DecidableEq (β a)]
    (as : List α) (B : ∀ a, OrderedEnumeration (β a)) (a : α) (b : β a) (ha : a ∈ as) :
    (as.flatMap (fun i => (B i).entries.map (Sigma.mk i))).idxOf ⟨a, b⟩ =
      fiberOffset as B a + ((B a).numbering b).val := by
  induction as with
  | nil => exact (List.not_mem_nil ha).elim
  | cons x as ih =>
    rw [List.flatMap_cons]
    by_cases hx : x = a
    · subst x
      rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨b, (B a).complete b, rfl⟩), numbering_val]
      simpa only [fiberOffset, List.idxOf_cons_self, List.take_zero, List.map_nil, List.sum_nil,
        zero_add] using idx_map (Sigma.mk a) (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
          (B a).entries b
    · have hn : (⟨a, b⟩ : Sigma β) ∉ (B x).entries.map (Sigma.mk x) := by
        intro hm
        obtain ⟨_, -, he⟩ := List.mem_map.mp hm
        exact hx (congrArg Sigma.fst he)
      rw [List.idxOf_append_of_notMem hn, List.length_map,
        ih (List.mem_of_ne_of_mem (Ne.symm hx) ha)]
      simp only [fiberOffset, List.idxOf_cons_ne _ hx, List.take_succ_cons, List.map_cons,
        List.sum_cons, Nat.add_assoc]

/-- A dependent pair's position adds the size of the preceding fibers to its local position. -/
theorem sigma_numbering_val {β : α → Type*} [DecidableEq α] [∀ a, DecidableEq (β a)]
    (A : OrderedEnumeration α) (B : ∀ a, OrderedEnumeration (β a)) (a : α) (b : β a) :
    ((A.sigma B).numbering ⟨a, b⟩).val = fiberOffset A.entries B a + ((B a).numbering b).val :=
  idx_sigma A.entries B a b (A.complete a)

/-- A retained item is numbered by the count of retained entries strictly before it. -/
theorem idxOf_filter_eq_prefix {α : Type*} [BEq α] [LawfulBEq α] (xs : List α)
    (p : α → Bool) (x : α) (hx : x ∈ xs) (hp : p x = true) :
    (xs.filter p).idxOf x = ((xs.take (xs.idxOf x)).filter p).length := by
  induction xs with
  | nil => exact (List.not_mem_nil hx).elim
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      rw [List.filter_cons_of_pos hp, List.idxOf_cons_self, List.idxOf_cons_self]
      rfl
    · have ht := ih (List.mem_of_ne_of_mem (Ne.symm h) hx)
      by_cases hy : p y = true
      · rw [List.filter_cons_of_pos hy, List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ h,
          List.take_succ_cons, List.filter_cons_of_pos hy, List.length_cons, ht]
      · rw [List.filter_cons_of_neg hy, List.idxOf_cons_ne _ h, List.take_succ_cons,
          List.filter_cons_of_neg hy, ht]

end Cslib.Complexity.PolynomialEncoding.OrderedEnumeration
