/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientKernelCokernelZero

/-!
# Actual original-cycle quotient of a coefficient homology-map image

Original cycle images map to the actual linear image of the native homology
map by their target class. Original source cycle representatives prove
surjectivity; the kernel is exactly the relative actual target boundary module.
Native quotient-by-kernel equivalence completes the kernel/image/cokernel cycle
models without a generic image or filtration sequence factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **The actual original target cycle images form the native cycle-image submodule.**
For original `b:S→T`, ring `A`, source `r`, and degree `m`,
\(Z_1(b)=\operatorname{range}Z(b)\subseteq Z_r^m(T)\).

Source: the actual native original complex cycle map.
-/
def coefficientImageCycles : Submodule A (coefficientCycles r T m) :=
  (coefficientCycleMap r b m).hom.range

/-- **The original image boundaries are the actual target boundaries inside the cycle image.**
For original `b,r,m`, \(B_1(b)=\{z\in Z_1(b):z.val\in B_r^m(T)\}\).

Source: native comap of the actual target boundary submodule along the cycle-image inclusion.
-/
def coefficientImageBoundaries : Submodule A (coefficientImageCycles r b m) :=
  (coefficientBoundaries r T m).comap (coefficientImageCycles r b m).subtype

/-- **Actual original cycle images give their native homology-image classes.**
For original `b,r,m`, the map \(Z_1(b)\to\operatorname{range}H(b)\) sends each
actual target cycle image to its original native class, with an earned source class witness.

Source: original cycle-image representatives and native cycle-class naturality.
-/
def coefficientImageClassMap : coefficientImageCycles r b m →ₗ[A]
    ((coefficientHomologyFunctor r m).map b).hom.range :=
  LinearMap.codRestrict _
    ((coefficientCycleClass r T m).hom.comp (coefficientImageCycles r b m).subtype)
    (fun z => by
      obtain ⟨x, hx⟩ := z.property
      refine ⟨(coefficientCycleClass r S m).hom x, ?_⟩
      have hn := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
        (coefficientHomologyFunctor r m).obj T => f.hom x)
        (coefficientCycleClass_naturality r b m)
      change ((coefficientHomologyFunctor r m).map b).hom
          ((coefficientCycleClass r S m).hom x) =
        (coefficientCycleClass r T m).hom ((coefficientCycleMap r b m).hom x) at hn
      exact hn.trans (congrArg (coefficientCycleClass r T m).hom hx))

/-- **The actual cycle-image class map is onto the full native homology-map image.**
For original `b,r,m`, any actual homology-image vector has an original source
homology preimage, then an original source cycle representative giving the image cycle.

Source: native image membership and earned original source cycle-class surjectivity.
-/
theorem coefficientImageClassMap_surjective :
    Function.Surjective (coefficientImageClassMap r b m) := by
  intro h
  obtain ⟨h', hh'⟩ := h.property
  obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h'
  refine ⟨⟨(coefficientCycleMap r b m).hom z, ⟨z, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  have hn := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj T => f.hom z)
    (coefficientCycleClass_naturality r b m)
  exact hn.symm.trans ((congrArg ((coefficientHomologyFunctor r m).map b).hom hz).trans hh')

/-- **The actual image-class map has exactly the relative original target boundary kernel.**
For original `b,r,m`, \(\ker(Z_1(b)\to\operatorname{range}H(b))=B_1(b)\), by the
native target class-zero boundary criterion.

Source: actual image-class corestriction and original target boundary equivalence.
-/
theorem coefficientImageClassMap_kernel :
    (coefficientImageClassMap r b m).ker = coefficientImageBoundaries r b m := by
  apply Submodule.ext
  intro z
  change coefficientImageClassMap r b m z = 0 ↔ z.val ∈ coefficientBoundaries r T m
  constructor
  · intro h
    exact (coefficientCycleClass_zero_iff r T m z.val).mp (congrArg Subtype.val h)
  · intro hz
    apply Subtype.ext
    exact (coefficientCycleClass_zero_iff r T m z.val).mpr hz

/-- **The actual cycle-image relative quotient is the full native linear homology image.**
For original `b,r,m`, \(Z_1(b)/B_1(b)\simeq_A\operatorname{range}H(b)\), using
the earned original surjective class map and proved relative boundary kernel.

Source: native equal-submodule quotient and surjective linear-map kernel equivalence.
-/
def coefficientHomologyImageEquiv :
    (coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) ≃ₗ[A]
      ((coefficientHomologyFunctor r m).map b).hom.range :=
  (Submodule.quotEquivOfEq _ _ (coefficientImageClassMap_kernel r b m).symm).trans
    ((coefficientImageClassMap r b m).quotKerEquivOfSurjective
      (coefficientImageClassMap_surjective r b m))

/-- **The actual homology-image chart retains every original cycle-image class.**
For original `b,r,m` and `z∈Z_1(b)`, `[z]` maps to the native homology-image vector
whose original underlying target class is `[z.val]`.

Source: native quotient equivalence representatives and actual original image class map.
-/
theorem coefficientHomologyImageEquiv_mk (z : coefficientImageCycles r b m) :
    coefficientHomologyImageEquiv r b m (Submodule.Quotient.mk z) =
      coefficientImageClassMap r b m z := by
  simp only [coefficientHomologyImageEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- **An original source cycle maps to its actual target-image class under the image
quotient chart.**
For original `b,r,m,z`, the quotient of the actual cycle image reads the native
homology vector `H(b)([z])` in its linear image submodule.

Source: the earned original image chart and native cycle-class naturality.
-/
theorem coefficientHomologyImageEquiv_cycle_value (z : coefficientCycles r S m) :
    (coefficientHomologyImageEquiv r b m (Submodule.Quotient.mk
      (⟨(coefficientCycleMap r b m).hom z, ⟨z, rfl⟩⟩ : coefficientImageCycles r b m))).val =
      ((coefficientHomologyFunctor r m).map b).hom ((coefficientCycleClass r S m).hom z) := by
  rw [coefficientHomologyImageEquiv_mk]
  exact (congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj T => f.hom z)
    (coefficientCycleClass_naturality r b m)).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
