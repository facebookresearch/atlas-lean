/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Linear.Yoneda.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Ground-linear dual homology with an injective target

In an abelian linear category, represented linear Hom into an injective
object is exact. Its epimorphism preimages are the actual injective
extensions across the opposite monomorphism. Dualizing a complex through
this functor therefore identifies its homology with linear Hom from the
original homology object to the injective target.

The comparison uses native opposite-complex homology and native homology
preservation. It is natural under every original complex map and requires
no projectivity of the complex terms. The scalar ring, object, morphism
and degree universes are independent.
-/

@[expose] public section
noncomputable section

universe r u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

variable (R : Type r) [CommRing R]
  (C : Type u) [Category.{v} C] [Abelian C] [Linear R C]
  (I : C) [Injective I]

/-- Injective extension gives actual epimorphism preimages for represented
linear Hom into the injective object. -/
instance linearYoneda_injective_preservesEpimorphisms :
    ((linearYoneda R C).obj I).PreservesEpimorphisms where
  preserves {X Y} f hf := by
    apply (ModuleCat.epi_iff_surjective _).2
    intro g
    exact ⟨Injective.factorThru g f.unop, Injective.comp_factorThru g f.unop⟩

/-- Kernel preservation and injective extension make ground-linear Hom
into the target preserve native homology. -/
instance linearYoneda_injective_preservesHomology :
    ((linearYoneda R C).obj I).PreservesHomology := by
  apply Functor.preservesHomology_of_preservesEpis_and_kernels

instance linearYoneda_injective_preservesFiniteColimits :
    PreservesFiniteColimits ((linearYoneda R C).obj I) := by
  apply Functor.preservesFiniteColimits_of_preservesHomology

end CategoryTheory

namespace HomologicalComplex

variable (R : Type r) [CommRing R]
  (C : Type u) [Category.{v} C] [Abelian C] [Linear R C]
  (I : C) {ι : Type w} (c : ComplexShape ι)

/-- The actual opposite complex followed by represented ground-linear
Hom, with differential given by precomposition. -/
def linearDualComplex (K : HomologicalComplex C c) :
    HomologicalComplex (ModuleCat.{v} R) c.symm :=
  (((linearYoneda R C).obj I).mapHomologicalComplex c.symm).obj K.op

/-- Every original complex map induces its contravariant ground-linear
dual map; its degreewise map is actual precomposition. -/
def linearDualMap {K L : HomologicalComplex C c} (f : K ⟶ L) :
    linearDualComplex R C I c L ⟶ linearDualComplex R C I c K :=
  (((linearYoneda R C).obj I).mapHomologicalComplex c.symm).map
    ((opFunctor C c).map f.op)

/-- A target morphism acts by actual postcomposition on every dual
degree object. This does not require injectivity of either target. -/
def linearDualTargetMap {I' : C} (a : I ⟶ I') (K : HomologicalComplex C c) :
    linearDualComplex R C I c K ⟶ linearDualComplex R C I' c K :=
  (NatTrans.mapHomologicalComplex ((linearYoneda R C).map a) c.symm).app K.op

/-- Original complex isomorphisms give the contravariant dual
isomorphism through the actual opposite-complex functor. -/
def linearDualIso {K L : HomologicalComplex C c} (e : K ≅ L) :
    linearDualComplex R C I c L ≅ linearDualComplex R C I c K :=
  (((linearYoneda R C).obj I).mapHomologicalComplex c.symm).mapIso
    ((opFunctor C c).mapIso e.op)

/-- A target isomorphism gives the actual postcomposition dual
isomorphism, with no injectivity assumption on the targets. -/
def linearDualTargetIso {I' : C} (a : I ≅ I') (K : HomologicalComplex C c) :
    linearDualComplex R C I c K ≅ linearDualComplex R C I' c K where
  hom := linearDualTargetMap R C I c a.hom K
  inv := linearDualTargetMap R C I' c a.inv K
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext f
    change (f ≫ a.hom) ≫ a.inv = f
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext f
    change (f ≫ a.inv) ≫ a.hom = f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Native homology preservation and the opposite homology isomorphism
identify dual homology with represented linear Hom from original homology. -/
def linearDualHomologyIso [Injective I] (K : HomologicalComplex C c) (n : ι) :
    (linearDualComplex R C I c K).homology n ≅
      ModuleCat.of R (K.homology n ⟶ I) :=
  (mapHomologyFunctorIso (c := c.symm) n ((linearYoneda R C).obj I)).app K.op ≪≫
    ((linearYoneda R C).obj I).mapIso (K.homologyOp n)

/-- The comparison reverses every original complex map by precomposition
on original homology, without a termwise projectivity assumption. -/
@[reassoc]
theorem linearDualHomologyIso_naturality [Injective I]
    {K L : HomologicalComplex C c} (f : K ⟶ L) (n : ι) :
    homologyMap (linearDualMap R C I c f) n ≫
      (linearDualHomologyIso R C I c K n).hom =
    (linearDualHomologyIso R C I c L n).hom ≫
      ((linearYoneda R C).obj I).map (homologyMap f n).op := by
  let F := (linearYoneda R C).obj I
  let g := (opFunctor C c).map f.op
  let e := mapHomologyFunctorIso (c := c.symm) n F
  have hMap : homologyMap ((F.mapHomologicalComplex c.symm).map g) n ≫ e.hom.app K.op =
      e.hom.app L.op ≫ F.map (homologyMap g n) := by
    simpa only [Functor.comp_map] using e.hom.naturality g
  have hOp : homologyMap g n ≫ (K.homologyOp n).hom =
      (L.homologyOp n).hom ≫ (homologyMap f n).op :=
    homologyOp_hom_naturality f n
  change homologyMap ((F.mapHomologicalComplex c.symm).map g) n ≫
      (e.hom.app K.op ≫ F.map (K.homologyOp n).hom) =
    (e.hom.app L.op ≫ F.map (L.homologyOp n).hom) ≫ F.map (homologyMap f n).op
  rw [← Category.assoc, hMap, Category.assoc, ← F.map_comp, hOp]
  simp only [Functor.map_comp, Category.assoc]

/-- Covariance in an injective ground target is the actual
postcomposition map on original homology Hom. -/
@[reassoc]
theorem linearDualHomologyIso_naturality_target [Injective I]
    {I' : C} [Injective I'] (a : I ⟶ I') (K : HomologicalComplex C c) (n : ι) :
    homologyMap (linearDualTargetMap R C I c a K) n ≫
      (linearDualHomologyIso R C I' c K n).hom =
    (linearDualHomologyIso R C I c K n).hom ≫
      ((linearYoneda R C).map a).app (op (K.homology n)) := by
  let F := (linearYoneda R C).obj I
  let G := (linearYoneda R C).obj I'
  let τ := (linearYoneda R C).map a
  let eF := mapHomologyFunctorIso (c := c.symm) n F
  let eG := mapHomologyFunctorIso (c := c.symm) n G
  have h := mapHomologyFunctorIso_naturality_transformation K.op n F G τ
  change homologyMap ((NatTrans.mapHomologicalComplex τ c.symm).app K.op) n ≫
      (eG.hom.app K.op ≫ G.map (K.homologyOp n).hom) =
    (eF.hom.app K.op ≫ F.map (K.homologyOp n).hom) ≫ τ.app (op (K.homology n))
  rw [← Category.assoc, h, Category.assoc, ← τ.naturality (K.homologyOp n).hom]
  simp only [Category.assoc]

end HomologicalComplex
