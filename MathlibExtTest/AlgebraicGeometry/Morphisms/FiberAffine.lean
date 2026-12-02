/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Morphisms.FiberAffine

/-! Tests for `MathlibExt.AlgebraicGeometry.Morphisms.FiberAffine`. -/

open AlgebraicGeometry CategoryTheory Limits

namespace FiberAffineTest

#check @AlgebraicGeometry.isIso_fiberMap_of_isPullback
#check @AlgebraicGeometry.fiberι_fiberMap_apply
#check @AlgebraicGeometry.fiberMap_comp_fiberToSpecResidueField
#check @AlgebraicGeometry.fiberι_fiberMap_comp_apply
#check @AlgebraicGeometry.Spec.fiberToSpecResidueFieldIso_hom_left_specMap_includeRight
#check @AlgebraicGeometry.Spec.comap_includeRight_fiberToSpecResidueFieldIso
#check @AlgebraicGeometry.Spec.fiberStalkIso

/-- The fibre of a morphism locally of finite presentation is locally of finite presentation
over the residue field. -/
example {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFinitePresentation f] (y : Y) :
    LocallyOfFinitePresentation (f.fiberToSpecResidueField y) :=
  inferInstance

/-- The morphism of affine schemes of a ring map of finite presentation is locally of finite
presentation. -/
example (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S] :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  inferInstance

/-- Along a pullback by an open immersion, the fibres are isomorphic. -/
example {P X Y Z : Scheme} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [IsOpenImmersion g] (y : Y) (z : snd.fiber y) :
    IsIso (pullback.map snd (Y.fromSpecResidueField y) f (Z.fromSpecResidueField (g y)) fst
      (Spec.map (g.residueFieldMap y)) g h.w.symm (by simp)) ∧
    f.fiberι (g y) (pullback.map snd (Y.fromSpecResidueField y) f (Z.fromSpecResidueField (g y))
      fst (Spec.map (g.residueFieldMap y)) g h.w.symm (by simp) z) = fst (snd.fiberι y z) :=
  ⟨isIso_fiberMap_of_isPullback h y, fiberι_fiberMap_apply h y z⟩

/-- The point of `Spec (κ(p) ⊗[R] S)` attached to a point `x` of `Spec S`, viewed in its fibre,
lies over `x`. -/
example {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : Spec (CommRingCat.of S)) :
    ((Spec.fiberToSpecResidueFieldIso R S
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))) x)).hom.left
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).asFiber x)).asIdeal.comap
        Algebra.TensorProduct.includeRight.toRingHom = x.asIdeal :=
  (Spec.comap_includeRight_fiberToSpecResidueFieldIso R S _ _).trans
    (congrArg PrimeSpectrum.asIdeal (Scheme.Hom.fiberι_asFiber _ x))

/-- The fibre of the restriction of a morphism to an open of the source is an open subscheme of
the fibre, over `Spec κ(y)`. -/
example {U X Y : Scheme} (i : U ⟶ X) [IsOpenImmersion i] (f : X ⟶ Y) (y : Y) :
    IsOpenImmersion (pullback.map (i ≫ f) (Y.fromSpecResidueField y) f
      (Y.fromSpecResidueField y) i (𝟙 _) (𝟙 _) (by simp) (by simp)) ∧
    pullback.map (i ≫ f) (Y.fromSpecResidueField y) f (Y.fromSpecResidueField y) i (𝟙 _) (𝟙 _)
      (by simp) (by simp) ≫ f.fiberToSpecResidueField y = (i ≫ f).fiberToSpecResidueField y :=
  ⟨inferInstance, fiberMap_comp_fiberToSpecResidueField i f y⟩

end FiberAffineTest
