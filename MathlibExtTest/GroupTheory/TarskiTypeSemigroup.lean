/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TarskiTypeSemigroup

open TarskiType
open scoped TarskiType

local instance : MulAction (Multiplicative ℤ) Unit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def point (k : ℕ) : BoundedSet Unit :=
  ⟨{((), (k : ℤ))}, ⟨k, by simp⟩⟩

private theorem shift_point (n r : ℕ) : shiftRep (point n) r = point (n + r) := by
  apply Subtype.ext
  rw [shiftRep_val]
  simp [point]

-- Downward motion must work: equivalence does not preserve the layer and is not reachability
-- by nonnegative shifts in the direction of the bijection.
example : ofSet (G := Multiplicative ℤ) (point 4) = ofSet (point 0) := by
  rw [show point 4 = shiftRep (point 0) 4 from (shift_point 0 4).symm, ofSet_shiftRep]

-- Summing a representative with itself must retain both copies, not take ordinary union.
example : ofSet (G := Multiplicative ℤ) (point 0) + ofSet (point 0) ≠ ofSet (point 0) := by
  have hd : Disjoint (point 0).val (shiftRep (point 0) 1).val := by
    rw [shift_point]
    simp [point]
  rw [add_ofSet_eq_shifted_union (r := 1) _ _ hd, shift_point]
  intro h
  obtain ⟨e, hs, ht⟩ := ofSet_eq_iff.mp h
  have h₀ : ((), (0 : ℤ)) ∈ e.source := by rw [hs]; exact Or.inl (by simp [point])
  have h₁ : ((), (1 : ℤ)) ∈ e.source := by rw [hs]; exact Or.inr (by simp [point])
  have ht₀ := e.toPartialEquiv.map_source h₀
  have ht₁ := e.toPartialEquiv.map_source h₁
  rw [ht] at ht₀ ht₁
  have hf : e ((), 0) = e ((), 1) :=
    (Set.mem_singleton_iff.mp ht₀).trans (Set.mem_singleton_iff.mp ht₁).symm
  have hbad := congrArg Prod.snd (e.toPartialEquiv.injOn h₀ h₁ hf)
  exact (by decide : (0 : ℤ) ≠ 1) hbad

-- The distinguished element contains the whole zero layer, not the empty set.
example : distinguished (G := Multiplicative ℤ) (X := Unit) = ofSet (point 0) := by
  unfold distinguished
  apply congrArg (ofSet (G := Multiplicative ℤ))
  apply Subtype.ext
  ext ⟨x, k⟩
  cases x
  simp [point]

-- The direction of the algebraic preorder is from one copy to two.
example : ofSet (G := Multiplicative ℤ) (point 0) ≤ ofSet (point 0) + ofSet (point 0) :=
  le_iff_exists_add.mpr ⟨ofSet (point 0), rfl⟩

local instance : MulAction (Multiplicative ℤ) Bool where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def atZero (b : Bool) : BoundedSet Bool :=
  ⟨{(b, (0 : ℤ))}, ⟨0, by simp⟩⟩

-- Equal cardinality is not enough: under the trivial action, distinct orbits stay distinct.
example : ofSet (G := Multiplicative ℤ) (atZero false) ≠ ofSet (atZero true) := by
  intro h
  obtain ⟨e, hs, ht⟩ := ofSet_eq_iff.mp h
  have hsrc : (false, (0 : ℤ)) ∈ e.source := by rw [hs]; simp [atZero]
  have htgt := e.toPartialEquiv.map_source hsrc
  rw [ht] at htgt
  obtain ⟨g, _, hmove⟩ := e.isDecompOn (false, 0) hsrc
  have hb : (e (false, 0)).1 = true := congrArg Prod.fst (Set.mem_singleton_iff.mp htgt)
  have hg : (e (false, 0)).1 = false := congrArg Prod.fst hmove
  exact Bool.false_ne_true (hg.symm.trans hb)
