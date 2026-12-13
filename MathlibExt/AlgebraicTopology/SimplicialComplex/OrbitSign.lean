/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Order.Setoid.Basic

/-! # The sign of a permutation counts singleton orbits as well as nontrivial cycles -/

public noncomputable section
open Function Equiv Equiv.Perm

namespace Equiv.Perm
variable {V : Type*} [Fintype V] (p : Perm V)

private lemma card_orbits [DecidableEq V] [Fintype (Quotient (SameCycle.setoid p))] :
    Fintype.card (Quotient (SameCycle.setoid p)) =
      Fintype.card (Function.fixedPoints p) + p.cycleFactorsFinset.card := by
  classical
  let label (v : V) : (Function.fixedPoints p) ⊕ p.cycleFactorsFinset := if h : p v = v then
    Sum.inl ⟨v,h⟩ else
    Sum.inr ⟨p.cycleOf v, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩
  have rel (x y) : p.SameCycle x y ↔ label x = label y := by
    by_cases hx : p x = x
    · by_cases hy : p y = y
      · simpa [label,hx,hy,Subtype.ext_iff] using
          (show p.SameCycle x y ↔ x = y from ⟨fun h => h.eq_of_left hx, fun h => h.sameCycle p⟩)
      · have hn : ¬ p.SameCycle x y := fun h => hy (h.apply_eq_self_iff.mp hx)
        simp [label,hx,hy,hn]
    · by_cases hy : p y = y
      · have hn : ¬ p.SameCycle x y := fun h => hx (h.apply_eq_self_iff.mpr hy)
        simp [label,hx,hy,hn]
      · simpa [label,hx,hy,Subtype.ext_iff] using
          (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx) (mem_support.mpr hy))
  have onto : Surjective label := by
    rintro (x|c)
    · exact ⟨x.val, by simp [label, show p x.val = x.val from x.2]⟩
    · obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support
      have e := (p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c.val c.2 x).mpr hx
      have hn := mem_support.mp (mem_cycleFactorsFinset_support_le c.2 hx)
      exact ⟨x, by simp [label,hn,← e]⟩
  let e : Quotient (SameCycle.setoid p) ≃ _ :=
    (Quotient.congrRight (r' := Setoid.ker label) rel).trans
      (Setoid.quotientKerEquivOfSurjective label onto)
  simpa using Fintype.card_congr e

/-- **The sign of a permutation from all its vertex orbits.**
On a finite set of $v$ elements with $r$ orbits, including singleton orbits, the sign
of a permutation is $(-1)^{v+r}$. In particular a fixed singleton contributes no change
of orientation.

Source: Derived here for the oriented-face count in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Exercise 4, printed p. 184. -/
lemma sign_eq_pow_card_add_orbits [DecidableEq V] :
    sign p = (-1 : ℤˣ) ^ (Fintype.card V + Nat.card (Quotient (SameCycle.setoid p))) := by
  classical
  let _ := Fintype.ofFinite (Quotient (SameCycle.setoid p))
  rw [sign_of_cycleType, Nat.card_eq_fintype_card, card_orbits, card_fixedPoints]
  have h := sum_cycleType_le p
  have e : p.cycleFactorsFinset.card = p.cycleType.card := by simp [cycleType_def]
  rw [e, show Fintype.card V + (Fintype.card V - p.cycleType.sum + p.cycleType.card) =
    (p.cycleType.sum + p.cycleType.card) + 2 * (Fintype.card V - p.cycleType.sum) by omega]
  simp [pow_add, pow_mul]

end Equiv.Perm
