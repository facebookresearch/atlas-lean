/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientHomologyCriteria
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual cycle subquotient of a native coefficient homology-map kernel

The original cycles whose image is an actual target boundary form a native
preimage submodule. The native class map into the actual homology-map kernel
is surjective and has exactly the relative original boundary kernel. Native
quotient-by-kernel equivalence then gives the actual linear and categorical
kernel charts. No restricted exactness or kernel isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **Actual cycles killed modulo target boundaries form the original preimage submodule.**
For original `b:S→T`, ring `A`, source `r`, and degree `m`,
\(Z_0(b)=Z(b)^{-1}(B_r^m(T))\subseteq Z_r^m(S)\).

Source: the actual native cycle map and target boundary submodule.
-/
def coefficientKilledCycles : Submodule A (coefficientCycles r S m) :=
  (coefficientBoundaries r T m).comap (coefficientCycleMap r b m).hom

/-- **The original relative boundaries lie inside the killed-cycle module.**
For original `b,r,m`, the submodule is
\(B_0(b)=\{z\in Z_0(b):z.val\in B_r^m(S)\}\), with the original source boundary predicate.

Source: native comap of the actual source boundary submodule along the killed-cycle inclusion.
-/
def coefficientKilledBoundaries : Submodule A (coefficientKilledCycles r b m) :=
  (coefficientBoundaries r S m).comap (coefficientKilledCycles r b m).subtype

/-- **Every actual original boundary belongs to the killed-cycle preimage.**
For original `b,r,m`, \(B_r^m(S)\subseteq Z_0(b)\), proved by the actual first-map
boundary transport of the original complex morphism.

Source: the published actual cycle-map boundary containment.
-/
theorem coefficientBoundaries_le_killedCycles :
    coefficientBoundaries r S m ≤ coefficientKilledCycles r b m := by
  intro z hz
  exact coefficientCycleMap_boundaries r b m z hz

/-- **The actual original class map corestricts to the native homology-map kernel.**
For original `b,r,m`, \(Z_0(b)\to\ker H(b)\) sends `z` to the original native class
`[z.val]`, whose image is zero by its actual target-boundary membership.

Source: the earned arbitrary-map cycle-class zero criterion and native linear corestriction.
-/
def coefficientKilledClassMap : coefficientKilledCycles r b m →ₗ[A]
    (((coefficientHomologyFunctor r m).map b).hom).ker :=
  LinearMap.codRestrict _
    ((coefficientCycleClass r S m).hom.comp (coefficientKilledCycles r b m).subtype)
    (fun z => (coefficientHomologyMap_class_zero_iff r b m z.val).mpr z.property)

/-- **The actual killed-class map retains the original source homology class.**
For original `b,r,m` and `z∈Z_0(b)`, its underlying kernel vector is `[z.val]`.

Source: native corestriction of the actual original class map.
-/
theorem coefficientKilledClassMap_val (z : coefficientKilledCycles r b m) :
    (coefficientKilledClassMap r b m z).val = (coefficientCycleClass r S m).hom z.val := rfl

/-- **The actual killed-class map is surjective onto the full native homology-map kernel.**
For original `b,r,m`, every actual kernel vector has an original cycle representative;
the actual map-zero condition proves that representative belongs to `Z_0(b)`.

Source: earned native cycle-class surjectivity and the actual target-boundary zero criterion.
-/
theorem coefficientKilledClassMap_surjective :
    Function.Surjective (coefficientKilledClassMap r b m) := by
  intro h
  obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h.val
  have hk : z ∈ coefficientKilledCycles r b m := by
    apply (coefficientHomologyMap_class_zero_iff r b m z).mp
    rw [hz]
    exact h.property
  refine ⟨⟨z, hk⟩, ?_⟩
  apply Subtype.ext
  exact hz

/-- **The actual killed-class map has exactly the original relative boundary kernel.**
For original `b,r,m`, \(\ker(Z_0(b)\to\ker H(b))=B_0(b)\), by the native
zero criterion for the original source homology class.

Source: actual class-map corestriction and original source boundary equivalence.
-/
theorem coefficientKilledClassMap_kernel :
    (coefficientKilledClassMap r b m).ker = coefficientKilledBoundaries r b m := by
  apply Submodule.ext
  intro z
  change coefficientKilledClassMap r b m z = 0 ↔ z.val ∈ coefficientBoundaries r S m
  constructor
  · intro h
    exact (coefficientCycleClass_zero_iff r S m z.val).mp (congrArg Subtype.val h)
  · intro hz
    apply Subtype.ext
    exact (coefficientCycleClass_zero_iff r S m z.val).mpr hz

/-- **The original killed-cycle relative quotient is the full native homology-map kernel.**
For original `b,r,m`,
\(Z_0(b)/B_0(b)\simeq_A\ker H(b)\), using the actual surjective class map and its
proved relative boundary kernel. No target equivalence is supplied as a premise.

Source: native quotient-by-equal-submodule and surjective linear-map kernel equivalence.
-/
def coefficientHomologyKernelEquiv :
    (coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) ≃ₗ[A]
      (((coefficientHomologyFunctor r m).map b).hom).ker :=
  (Submodule.quotEquivOfEq _ _ (coefficientKilledClassMap_kernel r b m).symm).trans
    ((coefficientKilledClassMap r b m).quotKerEquivOfSurjective
      (coefficientKilledClassMap_surjective r b m))

/-- **The actual native kernel equivalence sends the original quotient class to its killed class.**
For original `b,r,m` and `z∈Z_0(b)`, the class `[z]` is sent to the kernel vector
whose underlying native homology class is `[z.val]`.

Source: actual equal-submodule quotient and native surjective kernel-equivalence representatives.
-/
theorem coefficientHomologyKernelEquiv_mk (z : coefficientKilledCycles r b m) :
    coefficientHomologyKernelEquiv r b m (Submodule.Quotient.mk z) =
      coefficientKilledClassMap r b m z := by
  simp only [coefficientHomologyKernelEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- **The actual relative quotient gives its earned categorical homology-map kernel chart.**
For original `b,r,m`, the native module object of `Z_0(b)/B_0(b)` is isomorphic to
the categorical kernel of the actual module homology map, through the native linear kernel.

Source: earned original relative kernel equivalence and native `ModuleCat.kernelIsoKer`.
-/
def coefficientHomologyKernelIso :
    ModuleCat.of A (coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) ≅
      kernel ((coefficientHomologyFunctor r m).map b) :=
  (coefficientHomologyKernelEquiv r b m).toModuleIso ≪≫
    (ModuleCat.kernelIsoKer ((coefficientHomologyFunctor r m).map b)).symm

/-- **The actual categorical kernel chart retains the original kernel vector.**
For original `b,r,m` and relative quotient vector `z`, its native kernel inclusion
is the underlying homology vector of the earned linear kernel equivalence.

Source: the actual native categorical/linear kernel comparison inclusion.
-/
theorem coefficientHomologyKernelIso_inclusion
    (z : coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) :
    (kernel.ι ((coefficientHomologyFunctor r m).map b)).hom
        ((coefficientHomologyKernelIso r b m).hom.hom z) =
      (coefficientHomologyKernelEquiv r b m z).val :=
  congrArg (fun f : ModuleCat.of A (((coefficientHomologyFunctor r m).map b).hom.ker) ⟶
    (coefficientHomologyFunctor r m).obj S => f.hom (coefficientHomologyKernelEquiv r b m z))
    (ModuleCat.kernelIsoKer_inv_kernel_ι ((coefficientHomologyFunctor r m).map b))

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
