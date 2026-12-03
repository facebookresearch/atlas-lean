/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.ZModRestrictLowDegree
public import MathlibExt.RepresentationTheory.Rep.ZModRestrictRes
public import MathlibExt.RepresentationTheory.Rep.ZModRestrictTensor
public import MathlibExt.RepresentationTheory.Rep.CyclicPermutationCoinduced
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero cyclic cohomology classes under integer scalar restriction

For the trivial action of the cyclic group of order two on `ZMod 2`, the coordinate
one-cocycle and the product two-cocycle give nonzero classes. Their integral classes
are formed independently from the same functions, before applying either comparison.
The public additive and linear comparisons carry these actual classes to one another.

The permutation representation has a nontrivial generator action. Its coinduced
comparison and restriction along the trivial character retain distinct coordinates.
The residue tensor comparison also preserves a nonzero class over `ZMod 4`, and
the modulus-zero case retains the integer product `5 * 7 = 35`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory groupCohomology
open scoped TensorProduct

namespace ZModRestrictionNonzeroClients

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev A := Rep.trivial (ZMod 2) C₂ (ZMod 2)
private abbrev Aℤ := Rep.zmodRestrictInt 2 A
private def generator : C₂ := Multiplicative.ofAdd 1

private def z₁ : cocycles₁ A :=
  ⟨fun g => g.toAdd, (mem_cocycles₁_iff _).2 fun g h => by
    change g.toAdd + h.toAdd = h.toAdd + g.toAdd
    exact add_comm _ _⟩

private def z₁ℤ : cocycles₁ Aℤ :=
  ⟨fun g => g.toAdd, (mem_cocycles₁_iff _).2 fun g h => by
    change g.toAdd + h.toAdd = h.toAdd + g.toAdd
    exact add_comm _ _⟩

private def c₁ : H1 A := H1π A z₁
private def c₁ℤ : H1 Aℤ := H1π Aℤ z₁ℤ

private theorem c₁_ne_zero : c₁ ≠ 0 := by
  intro h
  have hvalue : (H1IsoOfIsTrivial A).hom c₁ (Additive.ofMul generator) = 1 := by
    rw [c₁, H1IsoOfIsTrivial_H1π_apply_apply]
    rfl
  have hzero : (H1IsoOfIsTrivial A).hom c₁ (Additive.ofMul generator) = 0 := by
    rw [h]
    simp
  exact one_ne_zero (hvalue.symm.trans hzero)

private theorem z₁_comparison : cocycles₁ZModRestrictIntEquiv 2 A z₁ = z₁ℤ := by
  ext g
  rfl

private theorem c₁_comparison : H1ZModRestrictIntAddEquiv 2 A c₁ = c₁ℤ := by
  rw [c₁, H1ZModRestrictIntAddEquiv_H1π, z₁_comparison]
  rfl

example : c₁ ≠ 0 := c₁_ne_zero

example : H1ZModRestrictIntAddEquiv 2 A c₁ = c₁ℤ := c₁_comparison

example : c₁ℤ ≠ 0 := by
  intro h
  apply c₁_ne_zero
  apply (H1ZModRestrictIntAddEquiv 2 A).injective
  rw [c₁_comparison, h, map_zero]

example : (H1ZModRestrictIntAddEquiv 2 A).symm c₁ℤ = c₁ := by
  rw [← c₁_comparison, AddEquiv.symm_apply_apply]

example : H1ZModRestrictIntLinearEquiv 2 A c₁ = c₁ℤ := by
  rw [H1ZModRestrictIntLinearEquiv_apply]
  exact c₁_comparison

private def z₂ : cocycles₂ A :=
  ⟨fun p => p.1.toAdd * p.2.toAdd, (mem_cocycles₂_iff _).2 fun g h j => by
    change (g.toAdd + h.toAdd) * j.toAdd + g.toAdd * h.toAdd =
      h.toAdd * j.toAdd + g.toAdd * (h.toAdd + j.toAdd)
    ring⟩

private def z₂ℤ : cocycles₂ Aℤ :=
  ⟨fun p => p.1.toAdd * p.2.toAdd, (mem_cocycles₂_iff _).2 fun g h j => by
    change (g.toAdd + h.toAdd) * j.toAdd + g.toAdd * h.toAdd =
      h.toAdd * j.toAdd + g.toAdd * (h.toAdd + j.toAdd)
    ring⟩

private def c₂ : H2 A := H2π A z₂
private def c₂ℤ : H2 Aℤ := H2π Aℤ z₂ℤ

private theorem c₂_ne_zero : c₂ ≠ 0 := by
  intro h
  change H2π A z₂ = 0 at h
  have hboundary := (H2π_eq_zero_iff z₂).1 h
  change ∃ f : C₂ → A, (d₁₂ A).hom f = (z₂ : C₂ × C₂ → A) at hboundary
  obtain ⟨f, hf⟩ := hboundary
  have hzero : f 1 = 0 := by
    have hvalue := congrFun hf (1, 1)
    change f 1 - f 1 + f 1 = 0 at hvalue
    simpa using hvalue
  have hvalue := congrFun hf (generator, generator)
  change f generator - f 1 + f generator = 1 at hvalue
  rw [hzero, sub_zero] at hvalue
  have hdouble : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hdouble] at hvalue
  exact zero_ne_one hvalue

private theorem z₂_comparison : cocycles₂ZModRestrictIntEquiv 2 A z₂ = z₂ℤ := by
  ext g h
  rfl

private theorem c₂_comparison : H2ZModRestrictIntAddEquiv 2 A c₂ = c₂ℤ := by
  rw [c₂, H2ZModRestrictIntAddEquiv_H2π, z₂_comparison]
  rfl

example : c₂ ≠ 0 := c₂_ne_zero

example : H2ZModRestrictIntAddEquiv 2 A c₂ = c₂ℤ := c₂_comparison

example : c₂ℤ ≠ 0 := by
  intro h
  apply c₂_ne_zero
  apply (H2ZModRestrictIntAddEquiv 2 A).injective
  rw [c₂_comparison, h, map_zero]

example : (H2ZModRestrictIntAddEquiv 2 A).symm c₂ℤ = c₂ := by
  rw [← c₂_comparison, AddEquiv.symm_apply_apply]

example : H2ZModRestrictIntLinearEquiv 2 A c₂ = c₂ℤ := by
  rw [H2ZModRestrictIntLinearEquiv_apply]
  exact c₂_comparison

private def χ : C₂ →* C₂ := MonoidHom.id C₂
private theorem χ_surjective : Function.Surjective χ := fun g => ⟨g, rfl⟩
private abbrev P := Rep.cyclicPermutation 2 χ A
private def p : ZMod 2 → A := fun i => i

example : P.ρ generator p 0 = 1 := by
  rw [Rep.cyclicPermutation_rho_apply]
  rfl

example : (Rep.cyclicPermutationAugmentation 2 χ A).hom p = 1 := by
  rw [Rep.cyclicPermutationAugmentation_apply]
  calc
    (∑ i : ZMod 2, p i) = ∑ i : Fin 2, p (ZMod.finEquiv 2 i) :=
      (Equiv.sum_comp (ZMod.finEquiv 2).toEquiv p).symm
    _ = 1 := by
      rw [Fin.sum_univ_two]
      rfl

example :
    (((Rep.cyclicPermutationCoinducedIso 2 χ χ_surjective A).hom.hom p :
      Rep.coind χ.ker.subtype (Rep.res χ.ker.subtype A)) : C₂ → A) generator = 1 := by
  rw [Rep.cyclicPermutationCoinducedIso_hom_apply]
  rfl

example :
    (Rep.res (1 : C₂ →* C₂) (Rep.zmodRestrictInt 2 P)).ρ generator
      ((zmodRestrictIntResIso 2 (1 : C₂ →* C₂) P).hom.hom p) 0 = 0 := by
  rfl

private abbrev A₄ := Rep.trivial (ZMod 4) C₂ (ZMod 4)

example :
    (TensorProduct.lid (ZMod 4) (ZMod 4))
      ((Rep.zmodRestrictIntTensorIso 4 A₄ A₄).hom.hom
        ((1 : A₄) ⊗ₜ[ℤ] (3 : A₄))) = 3 := by
  change (TensorProduct.lid (ZMod 4) (ZMod 4))
    ((1 : ZMod 4) ⊗ₜ[ZMod 4] (3 : ZMod 4)) = 3
  simp

private abbrev A₀ := Rep.trivial (ZMod 0) C₂ (ZMod 0)

example :
    (TensorProduct.lid (ZMod 0) (ZMod 0))
      ((Rep.zmodRestrictIntTensorIso 0 A₀ A₀).hom.hom
        ((5 : A₀) ⊗ₜ[ℤ] (7 : A₀))) = 35 := by
  change (5 : ZMod 0) * 7 = 35
  norm_num

end ZModRestrictionNonzeroClients
