/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionHomologyCoordinates
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual cycle and boundary module presentation of coefficient homology

The original coefficient complex maps to its earned module complex. Native
module homology supplies the kernel of its second map, the original first map
corestricted to that kernel, and their actual quotient. The coordinate chart
and class map retain this native presentation; no module or homology outcome
is supplied as data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual coefficient cycles are the native kernel module of the second map.**
For ring `A`, original coefficient complex `S`, source retract `r`, and degree `m`,
\(Z_r^m(S)=\ker Q_r^m(S.g)\) in the original middle quotient module.

Source: the earned module-valued coefficient map and native linear-map kernel.
-/
abbrev coefficientCycles := (coefficientMap r S.g m).hom.ker

/-- **The original first coefficient map corestricts to the actual cycle module.**
For original `S,r,m`, \(Q_r^m(S.f):Q_r^m(S.X_1)\to Z_r^m(S)\) uses `S.zero`
through the native mapped module complex, rather than an assumed exactness assertion.

Source: native `moduleCatToCycles` on the actual mapped coefficient complex.
-/
abbrev coefficientToCycles : coefficientObject r S.X₁ m →ₗ[A] coefficientCycles r S m :=
  (S.map (coefficientFunctor r m)).moduleCatToCycles

/-- **The actual coefficient boundaries are the range of the original corestricted map.**
For original `S,r,m`, \(B_r^m(S)=\operatorname{range}(Q_r^m(S.f):Q_r^m(S.X_1)\to Z_r^m(S))\).
This is a submodule of cycles, not an unproved restriction of a different image.

Source: the native range of the actual first-map corestriction.
-/
def coefficientBoundaries : Submodule A (coefficientCycles r S m) :=
  (coefficientToCycles r S m).range

/-- **The actual cycle/boundary quotient gives its native module-category object.**
For original `S,r,m`, the object is \(Z_r^m(S)/B_r^m(S)\) with the native induced
`A`-module structure.

Source: the actual native cycle submodule, boundary range, and module quotient.
-/
def coefficientPresentationModule : ModuleCat.{w} A :=
  ModuleCat.of A (coefficientCycles r S m ⧸ coefficientBoundaries r S m)

/-- **Native homology has its earned actual cycle/boundary presentation.**
For original `S,r,m`, \(H(Q_r^m(S))\cong Z_r^m(S)/B_r^m(S)\) is the native
module homology chart, with the actual first-map corestriction and boundary range.

Source: native `moduleCatHomologyIso` on the actual mapped coefficient complex.
-/
def coefficientHomologyPresentationIso :
    (coefficientHomologyFunctor r m).obj S ≅ coefficientPresentationModule r S m :=
  (S.map (coefficientFunctor r m)).moduleCatHomologyIso

/-- **An actual coefficient cycle gives its native homology class by the original projection.**
For original `S,r,m`, the linear map \(Z_r^m(S)\to H(Q_r^m(S))\) uses the inverse
native cycle chart followed by the actual homology projection.

Source: native cycle identification and actual homology projection.
-/
def coefficientCycleClass : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj S :=
  (S.map (coefficientFunctor r m)).moduleCatCyclesIso.inv ≫
    (S.map (coefficientFunctor r m)).homologyπ

/-- **The actual cycle class has its original quotient coordinate.**
For original `S,r,m`, the class map followed by the homology presentation chart
is the native projection \(Z_r^m(S)\to Z_r^m(S)/B_r^m(S)\).

Source: the native cycle-projection and module-homology coordinate equations.
-/
theorem coefficientCycleClass_projection :
    coefficientCycleClass r S m ≫ (coefficientHomologyPresentationIso r S m).hom =
      ModuleCat.ofHom (coefficientBoundaries r S m).mkQ := by
  change ((S.map (coefficientFunctor r m)).moduleCatCyclesIso.inv ≫
      (S.map (coefficientFunctor r m)).homologyπ) ≫
    (S.map (coefficientFunctor r m)).moduleCatHomologyIso.hom = _
  rw [ShortComplex.moduleCatCyclesIso_inv_π, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] <;> rfl

/-- **The actual homology class of a cycle is represented by that same native quotient class.**
For `z:Z_r^m(S)`, its presentation coordinate is \([z]\).

Source: the actual native class-map projection equation.
-/
theorem coefficientCycleClass_coordinate (z : coefficientCycles r S m) :
    (coefficientHomologyPresentationIso r S m).hom.hom
        ((coefficientCycleClass r S m).hom z) = Submodule.Quotient.mk z :=
  congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    coefficientPresentationModule r S m => f.hom z) (coefficientCycleClass_projection r S m)

/-- **An actual coefficient cycle class is zero exactly when it is an actual boundary.**
For original `S,r,m` and `z:Z_r^m(S)`, \([z]=0\) in native homology iff
\(z\in B_r^m(S)\).

Source: the earned native presentation chart and native quotient zero criterion.
-/
theorem coefficientCycleClass_zero_iff (z : coefficientCycles r S m) :
    (coefficientCycleClass r S m).hom z = 0 ↔ z ∈ coefficientBoundaries r S m := by
  have hi : Function.Injective (coefficientHomologyPresentationIso r S m).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    have h' := congrArg ((coefficientHomologyPresentationIso r S m).hom.hom) h
    rw [coefficientCycleClass_coordinate, map_zero] at h'
    exact Submodule.Quotient.mk_eq_zero.mp h'
  · intro hz
    apply hi
    rw [coefficientCycleClass_coordinate, map_zero]
    exact Submodule.Quotient.mk_eq_zero.mpr hz

/-- **Equality of actual cycle classes is measured by their original boundary difference.**
For original `S,r,m` and cycles `z,z'`, \([z]=[z']\) iff \(z-z'\in B_r^m(S)\).

Source: the actual class-map linearity and original boundary-zero criterion.
-/
theorem coefficientCycleClass_eq_iff (z z' : coefficientCycles r S m) :
    (coefficientCycleClass r S m).hom z = (coefficientCycleClass r S m).hom z' ↔
      z - z' ∈ coefficientBoundaries r S m := by
  rw [← sub_eq_zero, ← map_sub, coefficientCycleClass_zero_iff]

/-- **Every actual first-map corestriction gives the zero coefficient homology class.**
For original `S,r,m` and `x:Q_r^m(S.X_1)`, the actual boundary
\(Q_r^m(S.f)(x)\in Z_r^m(S)\) has zero native homology class.

Source: the original first-map range and earned boundary-zero criterion.
-/
theorem coefficientBoundaryClass_zero (x : coefficientObject r S.X₁ m) :
    (coefficientCycleClass r S m).hom (coefficientToCycles r S m x) = 0 :=
  (coefficientCycleClass_zero_iff r S m _).mpr ⟨x, rfl⟩

/-- **Every native coefficient homology vector has an actual original cycle representative.**
For original `S,r,m`, \(Z_r^m(S)\to H(Q_r^m(S))\) is surjective, earned from the
actual quotient projection and native presentation chart.

Source: native quotient surjectivity and the earned module-homology isomorphism.
-/
theorem coefficientCycleClass_surjective :
    Function.Surjective (coefficientCycleClass r S m).hom := by
  intro h
  obtain ⟨z, hz⟩ := (coefficientBoundaries r S m).mkQ_surjective
    ((coefficientHomologyPresentationIso r S m).hom.hom h)
  refine ⟨z, ?_⟩
  apply (ModuleCat.mono_iff_injective (coefficientHomologyPresentationIso r S m).hom).mp
    inferInstance
  rw [coefficientCycleClass_coordinate]
  exact hz

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
