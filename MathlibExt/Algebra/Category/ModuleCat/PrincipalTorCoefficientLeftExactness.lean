/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorPresentationCriteria
public import Mathlib.Algebra.Exact.Basic

/-!
# Left exactness in the coefficient of a regular principal quotient

For an original exact pair of linear coefficient maps with monic first
map, their actual first-derived coefficient transformations are exact.
A coefficient in the middle kernel has an original source lift. Its
annihilation follows from monicity of the original first map.

This gives the first two exact positions of a short exact coefficient
sequence, without claiming surjectivity at its last Tor term. The proof
uses the same original coefficients and canonical derived classes; it
does not use coefficient flatness or choose a resolution of a coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]
  {M N P : ModuleCat.{max u v} R} (g : M ⟶ N) (h : N ⟶ P)

/-- An exact original coefficient pair remains exact at the middle first Tor term. -/
theorem principalRightTorCoefficient_exact (a : R) (ha : IsLeftRegular a)
    [Mono g] (hex : Function.Exact g.hom h.hom) :
    Function.Exact
      ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{u, v} R a)).hom
      ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map h) 1).app
        (quotient.{u, v} R a)).hom := by
  intro y
  constructor
  · intro hy
    let n := (principalRightTorOneIso.{u, v} R N a ha).hom.hom y
    have hr := principalRightTorCoefficient_read.{u, v} R N h a ha y
    rw [hy, map_zero] at hr
    have hz : h.hom n.val = 0 := hr.symm
    obtain ⟨m, hm⟩ := (hex n.val).1 hz
    have hma : a • m = 0 := by
      apply (ModuleCat.mono_iff_injective g).1 inferInstance
      rw [g.hom.map_smul, hm, n.property, map_zero]
    refine ⟨principalRightTorOneClass.{u, v} R M a ha m hma, ?_⟩
    apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R N a ha).hom).1
      (by infer_instance)
    apply Subtype.ext
    rw [principalRightTorCoefficient_read, principalRightTorOneClass_read]
    exact hm
  · rintro ⟨x, hx⟩
    apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{u, v} R P a ha).hom).1
      (by infer_instance)
    rw [map_zero]
    apply Subtype.ext
    rw [principalRightTorCoefficient_read, ← hx, principalRightTorCoefficient_read]
    exact (hex (g.hom ((principalRightTorOneIso.{u, v} R M a ha).hom.hom x).val)).2
      ⟨((principalRightTorOneIso.{u, v} R M a ha).hom.hom x).val, rfl⟩

/-- Original short-exact coefficients give a monic first map and the middle exact position. -/
theorem principalRightTorCoefficient_mono_and_exact (a : R) (ha : IsLeftRegular a)
    [Mono g] (hex : Function.Exact g.hom h.hom) :
    Mono ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
      (quotient.{u, v} R a)) ∧
    Function.Exact
      ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{u, v} R a)).hom
      ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map h) 1).app
        (quotient.{u, v} R a)).hom :=
  ⟨principalRightTorCoefficient_mono.{u, v} R M g a ha,
    principalRightTorCoefficient_exact.{u, v} R g h a ha hex⟩

end ModuleCat.RegularElement
