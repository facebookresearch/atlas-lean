/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientHomologyKernel

/-!
# Actual target-cycle quotient of a native coefficient homology-map cokernel

The actual target cycle-class map followed by native cokernel projection is
surjective. Its kernel is proved to be the sum of target boundaries and the
actual original cycle-map image, using original cycle representatives and class
differences. Native quotient-by-kernel equivalence gives the actual categorical
cokernel chart; no generic filtration sequence or desired cokernel is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **Actual target boundaries and original cycle images form the native cokernel span.**
For original `b:S→T`, ring `A`, source `r`, and degree `m`,
\(W(b)=B_r^m(T)+\operatorname{range}Z(b)\subseteq Z_r^m(T)\).

Source: the actual target boundary submodule and original cycle-map range.
-/
def coefficientCokernelSpan : Submodule A (coefficientCycles r T m) :=
  coefficientBoundaries r T m ⊔ (coefficientCycleMap r b m).hom.range

/-- **The actual target cycle class maps to the native homology-map cokernel.**
For original `b,r,m`, \(Z_r^m(T)\to\operatorname{coker}H(b)\) sends `z` to the
native cokernel projection of the original target class `[z]`.

Source: the actual target class map and native module cokernel projection.
-/
def coefficientCokernelClassMap : coefficientCycles r T m →ₗ[A]
    cokernel ((coefficientHomologyFunctor r m).map b) :=
  (cokernel.π ((coefficientHomologyFunctor r m).map b)).hom.comp
    (coefficientCycleClass r T m).hom

private theorem cokernel_projection_zero_iff_range
    (h : (coefficientHomologyFunctor r m).obj T) :
    (cokernel.π ((coefficientHomologyFunctor r m).map b)).hom h = 0 ↔
      h ∈ ((coefficientHomologyFunctor r m).map b).hom.range := by
  let e := ModuleCat.cokernelIsoRangeQuotient ((coefficientHomologyFunctor r m).map b)
  have hi : Function.Injective e.hom.hom := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have hp : e.hom.hom ((cokernel.π ((coefficientHomologyFunctor r m).map b)).hom h) =
      Submodule.Quotient.mk h :=
    congrArg (fun f : (coefficientHomologyFunctor r m).obj T ⟶
      ModuleCat.of A ((coefficientHomologyFunctor r m).obj T ⧸
        ((coefficientHomologyFunctor r m).map b).hom.range) => f.hom h)
      (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
        ((coefficientHomologyFunctor r m).map b))
  constructor
  · intro hz
    have hz' := congrArg e.hom.hom hz
    rw [hp, map_zero] at hz'
    exact Submodule.Quotient.mk_eq_zero.mp hz'
  · intro hr
    apply hi
    rw [hp, map_zero]
    exact Submodule.Quotient.mk_eq_zero.mpr hr

/-- **A target cycle is killed by the actual cokernel class map exactly when its class
is an image.**
For original `b,r,m` and target cycle `z`, the criterion is
`C(b)(z)=0` iff `[z]` belongs to the actual range of the native homology map `H(b)`.

Source: native cokernel projection zero criterion on the original target class.
-/
theorem coefficientCokernelClassMap_zero_iff_range (z : coefficientCycles r T m) :
    coefficientCokernelClassMap r b m z = 0 ↔
      (coefficientCycleClass r T m).hom z ∈ ((coefficientHomologyFunctor r m).map b).hom.range :=
  cokernel_projection_zero_iff_range r b m ((coefficientCycleClass r T m).hom z)

/-- **Every actual target cokernel vector has an original target-cycle representative.**
For original `b,r,m`, the actual target cycle map onto `coker H(b)` is surjective,
by the earned target class surjection and native cokernel projection.

Source: actual native target cycle representatives and epimorphic cokernel projection.
-/
theorem coefficientCokernelClassMap_surjective :
    Function.Surjective (coefficientCokernelClassMap r b m) := by
  intro h
  have hs : Function.Surjective (cokernel.π ((coefficientHomologyFunctor r m).map b)).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨h', hh'⟩ := hs h
  obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r T m h'
  exact ⟨z, (congrArg (cokernel.π ((coefficientHomologyFunctor r m).map b)).hom hz).trans hh'⟩

/-- **Every actual original cycle-map image is killed by the native cokernel class map.**
For original `b,r,m` and `z∈Z_r^m(S)`, the target class of `Z(b)(z)` is the image
of `[z]` under the actual `H(b)`, so its native cokernel projection is zero.

Source: original cycle-class naturality and native cokernel condition.
-/
theorem coefficientCokernelClassMap_image_zero (z : coefficientCycles r S m) :
    coefficientCokernelClassMap r b m ((coefficientCycleMap r b m).hom z) = 0 := by
  have hn := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj T => f.hom z)
    (coefficientCycleClass_naturality r b m)
  change ((coefficientHomologyFunctor r m).map b).hom ((coefficientCycleClass r S m).hom z) =
    (coefficientCycleClass r T m).hom ((coefficientCycleMap r b m).hom z) at hn
  change (cokernel.π ((coefficientHomologyFunctor r m).map b)).hom
    ((coefficientCycleClass r T m).hom ((coefficientCycleMap r b m).hom z)) = 0
  rw [← hn]
  exact congrArg (fun f : (coefficientHomologyFunctor r m).obj S ⟶
    cokernel ((coefficientHomologyFunctor r m).map b) =>
      f.hom ((coefficientCycleClass r S m).hom z))
    (cokernel.condition ((coefficientHomologyFunctor r m).map b))

/-- **The actual target boundary/image span is killed by the native cokernel class map.**
For original `b,r,m`, \(W(b)\subseteq\ker(Z_r^m(T)\to\operatorname{coker}H(b))\),
by target boundary vanishing and the actual original cycle-image condition.

Source: native kernel submodule closure, original boundaries, and actual image-class zero.
-/
theorem coefficientCokernelSpan_le_kernel :
    coefficientCokernelSpan r b m ≤ (coefficientCokernelClassMap r b m).ker := by
  apply sup_le
  · intro z hz
    change (cokernel.π ((coefficientHomologyFunctor r m).map b)).hom
      ((coefficientCycleClass r T m).hom z) = 0
    rw [(coefficientCycleClass_zero_iff r T m z).mpr hz, map_zero]
  · rintro z ⟨x, rfl⟩
    exact coefficientCokernelClassMap_image_zero r b m x

/-- **The actual target cokernel-class map has exactly the original boundary/image span kernel.**
For original `b,r,m`, a killed target cycle class has an actual source homology
preimage, then an original source cycle representative. Their actual target cycle
difference is a boundary, proving \(\ker C(b)=W(b)\).

Source: native cokernel range criterion and earned original cycle-class difference lifting.
-/
theorem coefficientCokernelClassMap_kernel :
    (coefficientCokernelClassMap r b m).ker = coefficientCokernelSpan r b m := by
  apply Submodule.ext
  intro z
  constructor
  · intro hz
    obtain ⟨h, hh⟩ := (cokernel_projection_zero_iff_range r b m
      ((coefficientCycleClass r T m).hom z)).mp hz
    obtain ⟨x, hx⟩ := coefficientCycleClass_surjective r S m h
    have hn := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
      (coefficientHomologyFunctor r m).obj T => f.hom x)
      (coefficientCycleClass_naturality r b m)
    have he : (coefficientCycleClass r T m).hom z =
        (coefficientCycleClass r T m).hom ((coefficientCycleMap r b m).hom x) :=
      hh.symm.trans ((congrArg ((coefficientHomologyFunctor r m).map b).hom hx).symm.trans hn)
    have hb := (coefficientCycleClass_eq_iff r T m z _).mp he
    have hs := Submodule.add_mem_sup hb
      (show (coefficientCycleMap r b m).hom x ∈ (coefficientCycleMap r b m).hom.range from ⟨x, rfl⟩)
    simpa only [sub_add_cancel] using hs
  · exact coefficientCokernelSpan_le_kernel r b m

/-- **The actual target-cycle span quotient is the native homology-map cokernel.**
For original `b,r,m`,
\(Z_r^m(T)/(B_r^m(T)+\operatorname{range}Z(b))\simeq_A\operatorname{coker}H(b)\),
using the actual surjective cokernel-class map and its proved original span kernel.

Source: native equal-submodule quotient and surjective linear-map kernel equivalence.
-/
def coefficientHomologyCokernelEquiv :
    (coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) ≃ₗ[A]
      cokernel ((coefficientHomologyFunctor r m).map b) :=
  (Submodule.quotEquivOfEq _ _ (coefficientCokernelClassMap_kernel r b m).symm).trans
    ((coefficientCokernelClassMap r b m).quotKerEquivOfSurjective
      (coefficientCokernelClassMap_surjective r b m))

/-- **The actual cokernel equivalence retains the original target-cycle class.**
For original `b,r,m` and target cycle `z`, its quotient class is sent to the native
cokernel projection of the original target homology class `[z]`.

Source: native quotient kernel-equivalence representatives and the actual class map.
-/
theorem coefficientHomologyCokernelEquiv_mk (z : coefficientCycles r T m) :
    coefficientHomologyCokernelEquiv r b m (Submodule.Quotient.mk z) =
      coefficientCokernelClassMap r b m z := by
  simp only [coefficientHomologyCokernelEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- **The actual target span quotient gives the earned categorical cokernel chart.**
For original `b,r,m`, its native module object is isomorphic to the categorical
cokernel of the actual coefficient homology map, via the proved original class map.

Source: the actual native linear cokernel equivalence and module-category identification.
-/
def coefficientHomologyCokernelIso :
    ModuleCat.of A (coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) ≅
      cokernel ((coefficientHomologyFunctor r m).map b) :=
  (coefficientHomologyCokernelEquiv r b m).toModuleIso

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
