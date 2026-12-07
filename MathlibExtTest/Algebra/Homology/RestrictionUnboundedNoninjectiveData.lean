/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.DerivedCoextensionDyadicData
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.AB
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.NormNum

/-!
# Exact restriction with a genuine noninjective coefficient image

Restrict actual F2-modules to integer modules. The native restriction
functor is exact and preserves products. An actual native injective
presentation of the scalar module gives a chosen injective J and its
nonzero element given by the original unit-one inclusion.

The restricted module has characteristic two and is not injective over
the integers: its original element map from Z cannot extend through the
mono multiplication-by-two map. Consequently this exact restriction
cannot have an exact left adjoint. This supplies a coefficient client
for the new unbounded route where the earlier injective-image condition
is unavailable, without postulating a coefficient model or nonzero class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace RestrictionUnboundedNoninjectiveData

abbrev k := DerivedCoextensionDyadicData.k
abbrev C := DerivedCoextensionDyadicData.D
abbrev D := DerivedCoextensionDyadicData.C
abbrev F := DerivedCoextensionDyadicData.L
abbrev S : C := ModuleCat.of k k
abbrev J : C := Injective.under S
abbrev E : D := F.obj J

def element : E := (Injective.ι S).hom (1 : k)

theorem element_ne_zero : element ≠ 0 := by
  have hi := (ModuleCat.mono_iff_injective (Injective.ι S)).mp inferInstance
  intro h
  have hone : (1 : k) = 0 := hi (h.trans ((Injective.ι S).hom.map_zero).symm)
  exact one_ne_zero hone

theorem twice_zero (x : E) : (2 : ℤ) • x = 0 := by
  change DerivedCoextensionDyadicData.ringMap (2 : ℤ) • (x : J) = 0
  norm_num [DerivedCoextensionDyadicData.ringMap]

def doubleZ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom
  { toFun := fun x => 2 * x
    map_add' x y := mul_add 2 x y
    map_smul' r x := by
      change 2 * (r * x) = r * (2 * x)
      exact mul_left_comm 2 r x }

instance doubleZ_mono : Mono doubleZ := by
  apply (ModuleCat.mono_iff_injective doubleZ).mpr
  intro x y h
  change 2 * x = 2 * y at h
  omega

def elementMap : ModuleCat.of ℤ ℤ ⟶ E := ModuleCat.ofHom
  { toFun := fun x => x • element
    map_add' x y := add_smul x y element
    map_smul' r x := by
      change (r * x) • element = r • (x • element)
      exact mul_smul r x element }

/-- The literal integer extension obstruction earns failure of
injectivity of this exact coefficient image. -/
theorem image_not_injective : ¬ Injective E := by
  intro hE
  haveI := hE
  obtain ⟨h, hh⟩ := Injective.factors elementMap doubleZ
  have hone := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ E => f.hom (1 : ℤ)) hh
  change h.hom 2 = (1 : ℤ) • element at hone
  rw [one_smul] at hone
  have htwo := h.hom.map_smul (2 : ℤ) (1 : ℤ)
  change h.hom 2 = (2 : ℤ) • h.hom 1 at htwo
  rw [twice_zero] at htwo
  exact element_ne_zero (hone.symm.trans htwo)

theorem image_not_isZero : ¬ IsZero E := by
  intro h
  exact element_ne_zero (congrArg (fun f : E ⟶ E => f.hom element) (h.eq_of_src (𝟙 E) 0))

/-- Native injective transport itself rules out an exact left adjoint
for this actual restriction coefficient functor. -/
theorem no_exact_left_adjunction {L : D ⥤ C} [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ F) : False :=
  image_not_injective (adj.map_injective J inferInstance)

end RestrictionUnboundedNoninjectiveData
