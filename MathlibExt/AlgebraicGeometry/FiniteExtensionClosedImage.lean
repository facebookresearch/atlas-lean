/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FinitePointNormLines
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The residue field of a finite-extension point

The image is closed because a locally finite type morphism to a Jacobson scheme maps closed
points to closed points (Stacks Project, Tag 01TB). Its residue field embeds in the presenting
field; no algebraic-closure or separability assumption is needed.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.FiniteExtensionClosedImage

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FinitePointNormLines

/-- For a finite extension `E/K` and a point `x : Spec E → X` over `K` of a scheme `X` locally of
finite type over `K`, the closed image of `x`: the residue field `κ(y)` of the image point `y`, a
`K`-algebra through `X → Spec K` and finite over `K`; the closed immersion `Spec κ(y) → X`
(`fromSpecResidueField`); the `K`-embedding `κ(y) → E` induced by `x`; and the factorization of
`x` through `Spec κ(y)`. -/
def closedImage (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (x : ExtensionPoint (K := K) (E := E) X) : ClosedImage x := by
  let z := Scheme.SpecToEquivOfField E X.left x.left
  let y := z.1
  let i := X.left.fromSpecResidueField y
  let α := Spec.preimage (i ≫ X.hom)
  let β := z.2
  have hfac : Spec.map β ≫ i = x.left :=
    (Scheme.SpecToEquivOfField E X.left).symm_apply_apply x.left
  have hα : Spec.map α = i ≫ X.hom := Spec.map_preimage _
  have hscalar : α ≫ β = CommRingCat.ofHom (algebraMap K E) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, hα, ← Category.assoc, hfac]
    exact Over.w x
  letI : Algebra K (X.left.residueField y) := α.hom.toAlgebra
  let e : X.left.residueField y →ₐ[K] E :=
    { β.hom with commutes' := fun k ↦ congrArg (fun f : CommRingCat.of K ⟶ .of E ↦ f k) hscalar }
  letI : FiniteDimensional K (X.left.residueField y) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hloc : LocallyOfFiniteType (x.left ≫ X.hom) := by
    rw [Over.w x]
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K E)))
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : LocallyOfFiniteType x.left := locallyOfFiniteType_of_comp x.left X.hom
  have hy : IsClosed ({y} : Set X.left) :=
    x.left.closedPoints_subset_preimage_closedPoints (IsLocalRing.isClosed_singleton_closedPoint E)
  letI : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hy
  exact { residue := X.left.residueField y
          point := { map := Over.homMk i hα.symm, closed := ‹IsClosedImmersion i› }
          embedding := e
          factorization := hfac }

end MathlibExt.AlgebraicGeometry.FiniteExtensionClosedImage
