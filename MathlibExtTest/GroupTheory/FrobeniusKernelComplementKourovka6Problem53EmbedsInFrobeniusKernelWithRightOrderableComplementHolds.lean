/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53EmbedsInFrobeniusKernelWithRightOrderableComplementHolds
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Monoid.TypeTags

/-!
# Tests for right-orderable Frobenius complements

The integer complement example yields a nonidentity involution in the kernel. The rational
complement example yields two noncommuting kernel elements. Both use permutations of three points.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.53 (V. P.
Shunkov); resolution: V. V. Bludov, On Frobenius groups, Siberian Math. J. 38, no. 6 (1997),
1054-1056, zbMATH review Zbl 0941.20027, https://doi.org/10.1007/BF02675933.
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory
namespace
 FrobeniusKernelComplementKourovka6Problem53EmbedsInFrobeniusKernelWithRightOrderableComplementHolds

open MathlibExt.GroupTheory.FrobeniusGroupShared (IsFrobeniusGroup)
open MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted

example : ∃ (G : Type) (_ : Group G) (F H : Subgroup G), IsFrobeniusGroup F H ∧
    (∃ x : G, x ∈ F ∧ x ≠ 1 ∧ x * x = 1) ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  obtain ⟨G, inst, F, H, hG, ⟨ι, hinj, hF⟩, hH⟩ :=
    embedsInFrobeniusKernelWithRightOrderableComplement_holds
      (Equiv.Perm (Fin 3)) (Multiplicative ℤ) inferInstance
      ⟨inferInstance, fun a b c h => (mul_le_mul_iff_right c).mpr h⟩
  let : Group G := inst
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hs : s ≠ 1 := by
    intro h
    have he : (1 : Fin 3) = 0 := by
      simpa [s] using congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
    exact (by decide : (1 : Fin 3) ≠ 0) he
  refine ⟨G, inst, F, H, hG, ⟨ι s, hF ⟨s, rfl⟩, ?_, ?_⟩, hH⟩
  · intro h
    exact hs (hinj (h.trans ι.map_one.symm))
  · rw [← ι.map_mul, Equiv.swap_mul_self, ι.map_one]

example : ∃ (G : Type) (_ : Group G) (F H : Subgroup G), IsFrobeniusGroup F H ∧
    (∃ x y : G, x ∈ F ∧ y ∈ F ∧ x * y ≠ y * x) ∧
      Nonempty (H ≃* Multiplicative ℚ) := by
  obtain ⟨G, inst, F, H, hG, ⟨ι, hinj, hF⟩, hH⟩ :=
    embedsInFrobeniusKernelWithRightOrderableComplement_holds
      (Equiv.Perm (Fin 3)) (Multiplicative ℚ) inferInstance
      ⟨inferInstance, fun a b c h => (mul_le_mul_iff_right c).mpr h⟩
  let : Group G := inst
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hst : s * t ≠ t * s := by
    intro h
    have he : (1 : Fin 3) = 2 := by
      simpa [s, t, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
        congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
    exact (by decide : (1 : Fin 3) ≠ 2) he
  refine ⟨G, inst, F, H, hG, ⟨ι s, ι t, hF ⟨s, rfl⟩, hF ⟨t, rfl⟩, ?_⟩, hH⟩
  intro h
  exact hst (hinj (by simpa only [ι.map_mul] using h))

end
 FrobeniusKernelComplementKourovka6Problem53EmbedsInFrobeniusKernelWithRightOrderableComplementHolds
end MathlibExtTest.GroupTheory
