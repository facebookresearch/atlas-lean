/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.NoDivisibleSubgroupsModuloFG

/-!
# Tests for no divisible subgroups modulo finitely generated submodules

An additive homomorphism from the rationals to any of the quotients in the
main theorem is zero. This corollary applies in every cohomological degree
and constructs the required internal division on the image subgroup.
-/

open MathlibExt.RepresentationTheory.NoDivisibleSubgroupsModuloFGWanted

namespace MathlibExtTest.RepresentationTheory.NoDivisibleSubgroupsModuloFG

private theorem rational_maps_zero
    (G : ProfiniteGrp) (ℓ : ℕ) [Fact ℓ.Prime]
    (T : TopRep (PadicInt ℓ) G) [Module.Finite (PadicInt ℓ) T]
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(ℓ : PadicInt ℓ)} : Set (PadicInt ℓ))).adicModuleTopology T)
    (hAction : Continuous (fun p : G × T => T.ρ p.1 p.2))
    (n : ℕ) (Y : Submodule (PadicInt ℓ) (continuousCohomology n T)) (hY : Y.FG)
    (f : ℚ →+ ((continuousCohomology n T) ⧸ Y)) : f = 0 := by
  have hℓ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hDivisible : Function.Surjective (fun x : f.range => ℓ • x) := by
    intro x
    obtain ⟨r, hr⟩ := x.property
    refine ⟨⟨f (r / (ℓ : ℚ)), ⟨r / (ℓ : ℚ), rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change ℓ • f (r / (ℓ : ℚ)) = x.val
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hℓ, hr]
  have hRange :=
    no_divisible_subgroups_modulo_fg
      G ℓ T hTopology hAction n Y hY f.range hDivisible
  ext r
  have hr : f r ∈ f.range := ⟨r, rfl⟩
  rw [hRange, AddSubgroup.mem_bot] at hr
  exact hr

end MathlibExtTest.RepresentationTheory.NoDivisibleSubgroupsModuloFG
