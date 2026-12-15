/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassMap
public import MathlibExt.Algebra.Homology.HomComplex.HomologyRepresentatives

/-!
# Representable cochain homology and single-source classes

For an object `Z` in an abelian category and an integer cochain complex `K`,
the homology of the complex obtained by applying `Hom(Z, -)` is identified
with native homogeneous cohomology classes from `Z[0]` to `K`.

The complex comparison and the cocycle quotient are the existing single-source
Hom-complex constructions. This file assembles their homology comparison into
a functor, proves contravariant naturality in `Z`, and gives an explicit reader
for the class of a closed morphism `Z → K^n`. There is no bound on `K`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K K' L L' : CochainComplex C ℤ}

/-- The native homology-to-class equivalence respects simultaneous precomposition
and postcomposition. The two class maps have their usual variances. -/
theorem homologyAddEquiv_map (f : K' ⟶ K) (g : L ⟶ L') (n : ℤ)
    (x : (HomComplex K L).homology n) :
    homologyAddEquiv K' L' n (HomologicalComplex.homologyMap (map f g) n x) =
      CohomologyClass.postcomp g
        (CohomologyClass.precomp f (homologyAddEquiv K L n x)) := by
  let φ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat (.up ℤ) n).map
    (map f g)
  let t : Cocycle K L n →+ Cocycle K' L' n :=
    (Cocycle.postcompAddHom g).comp (Cocycle.precompAddHom f)
  let γ : ShortComplex.LeftHomologyMapData φ
      (leftHomologyData K L n) (leftHomologyData K' L' n) :=
    { φK := AddCommGrpCat.ofHom t
      φH := AddCommGrpCat.ofHom
        ((CohomologyClass.postcomp g).comp (CohomologyClass.precomp f))
      commi := by ext z; rfl
      commf' := by
        ext b
        apply Cocycle.ext
        exact mapLinear_δ f g _ n b
      commπ := by ext z; rfl }
  change (leftHomologyData K' L' n).homologyIso.hom
      (ShortComplex.homologyMap φ x) =
    γ.φH ((leftHomologyData K L n).homologyIso.hom x)
  exact ConcreteCategory.congr_hom γ.homologyMap_comm x

end CochainComplex.HomComplex

namespace CategoryTheory.DerivedCoyoneda

open CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Native homogeneous classes from the zero-degree single object, as a
covariant functor of the unbounded target complex. -/
def singleCohomologyClassFunctor (Z : C) (n : ℤ) :
    CochainComplex C ℤ ⥤ AddCommGrpCat.{v} where
  obj K := AddCommGrpCat.of (CohomologyClass ((singleFunctor C 0).obj Z) K n)
  map g := AddCommGrpCat.ofHom (CohomologyClass.postcomp g)
  map_id K := by ext x; exact CohomologyClass.postcomp_id x
  map_comp g h := by ext x; exact (CohomologyClass.postcomp_comp g h x).symm

/-- A morphism of generators acts by precomposition with its native single map. -/
def singleCohomologyClassPrecomp {Z Z' : C} (f : Z' ⟶ Z) (n : ℤ) :
    singleCohomologyClassFunctor Z n ⟶ singleCohomologyClassFunctor Z' n where
  app K := AddCommGrpCat.ofHom (CohomologyClass.precomp ((singleFunctor C 0).map f))
  naturality K L g := by
    ext x
    exact CohomologyClass.precomp_postcomp ((singleFunctor C 0).map f) g x

@[simp]
theorem singleCohomologyClassPrecomp_id (Z : C) (n : ℤ) :
    singleCohomologyClassPrecomp (𝟙 Z) n = 𝟙 (singleCohomologyClassFunctor Z n) := by
  ext K x
  simp [singleCohomologyClassPrecomp]

/-- Generator maps compose in contravariant order. -/
theorem singleCohomologyClassPrecomp_comp {Z Z' Z'' : C}
    (f : Z' ⟶ Z) (g : Z'' ⟶ Z') (n : ℤ) :
    singleCohomologyClassPrecomp f n ≫ singleCohomologyClassPrecomp g n =
      singleCohomologyClassPrecomp (g ≫ f) n := by
  ext K x
  change CohomologyClass.precomp ((singleFunctor C 0).map g)
      (CohomologyClass.precomp ((singleFunctor C 0).map f) x) = _
  rw [CohomologyClass.precomp_comp, ← Functor.map_comp]
  rfl

/-- Homology of represented cochains identifies with native single-source classes. -/
def singleCohomologyIso (Z : C) (K : CochainComplex C ℤ) (n : ℤ) :
    (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).obj K).homology n ≅
      AddCommGrpCat.of (CohomologyClass ((singleFunctor C 0).obj Z) K n) :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n).mapIso
      (mappedComplexIsoHomSingle Z K) ≪≫
    (HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) K n).toAddCommGrpIso

/-- The represented-homology class of a native cocycle is read by the native
Hom-complex projection after the inverse complex comparison. -/
theorem singleCohomologyIso_inv_mk (Z : C) (K : CochainComplex C ℤ) (n : ℤ)
    (z : Cocycle ((singleFunctor C 0).obj Z) K n) :
    (singleCohomologyIso Z K n).inv (CohomologyClass.mk z) =
      HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).inv n
        (HomComplex.cocycleClassMap ((singleFunctor C 0).obj Z) K n z) := by
  have hz := HomComplex.homologyAddEquiv_cocycleClassMap
    ((singleFunctor C 0).obj Z) K n z
  have hz' : (HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) K n).symm
      (CohomologyClass.mk z) =
    HomComplex.cocycleClassMap ((singleFunctor C 0).obj Z) K n z := by
    exact (HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) K n).symm_apply_eq.2
      hz.symm
  change HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).inv n
      ((HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) K n).symm
        (CohomologyClass.mk z)) = _
  rw [hz']

/-- The comparison is natural in the actual target-complex morphism. -/
theorem singleCohomologyIso_naturality (Z : C) {K L : CochainComplex C ℤ}
    (g : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).map g) n ≫
        (singleCohomologyIso Z L n).hom =
      (singleCohomologyIso Z K n).hom ≫
        (singleCohomologyClassFunctor Z n).map g := by
  ext x
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (mappedComplexIsoHomSingle_naturality Z g)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have hx := ConcreteCategory.congr_hom h x
  simp only [AddCommGrpCat.comp_apply] at hx
  change HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) L n
      (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z L).hom n
        (HomologicalComplex.homologyMap
          (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).map g) n x)) =
    CohomologyClass.postcomp g
      (HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) K n
        (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).hom n x))
  rw [hx]
  simpa only [CohomologyClass.precomp_id] using
    HomComplex.homologyAddEquiv_map (𝟙 ((singleFunctor C 0).obj Z)) g n
      (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).hom n x)

/-- The single-source homology chart, bundled as a natural isomorphism. -/
def singleCohomologyNatIso (Z : C) (n : ℤ) :
    (preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n ≅
      singleCohomologyClassFunctor Z n :=
  NatIso.ofComponents (fun K => singleCohomologyIso Z K n)
    (fun g => singleCohomologyIso_naturality Z g n)

/-- Single-source classes form an additive functor of the target complex. -/
instance singleCohomologyClassFunctor_additive (Z : C) (n : ℤ) :
    (singleCohomologyClassFunctor Z n).Additive :=
  Functor.additive_of_iso (singleCohomologyNatIso Z n)

/-- The existing single-complex chart also respects a morphism of generators. -/
theorem mappedComplexIsoHomSingle_generator {Z Z' : C} (f : Z' ⟶ Z)
    (K : CochainComplex C ℤ) :
    ((preadditiveCoyoneda.map f.op).mapHomologicalComplex (.up ℤ)).app K ≫
        (mappedComplexIsoHomSingle Z' K).hom =
      (mappedComplexIsoHomSingle Z K).hom ≫
        HomComplex.map ((singleFunctor C 0).map f) (𝟙 K) := by
  ext n a
  change Cochain.fromSingleMk (f ≫ a) (zero_add n) =
    ((Cochain.ofHom ((singleFunctor C 0).map f)).comp
      (Cochain.fromSingleMk a (zero_add n)) (zero_add n)).comp
        (Cochain.ofHom (𝟙 K)) (add_zero n)
  rw [Cochain.comp_id]
  exact Cochain.fromSingleMk_precomp f a (zero_add n)

/-- Contravariant generator naturality of the represented-homology class reader. -/
theorem singleCohomologyIso_generator {Z Z' : C} (f : Z' ⟶ Z)
    (K : CochainComplex C ℤ) (n : ℤ) :
    HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.map f.op).mapHomologicalComplex (.up ℤ)).app K) n ≫
        (singleCohomologyIso Z' K n).hom =
      (singleCohomologyIso Z K n).hom ≫
        (singleCohomologyClassPrecomp f n).app K := by
  ext x
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (mappedComplexIsoHomSingle_generator f K)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have hx := ConcreteCategory.congr_hom h x
  simp only [AddCommGrpCat.comp_apply] at hx
  change HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z') K n
      (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z' K).hom n
        (HomologicalComplex.homologyMap
          (((preadditiveCoyoneda.map f.op).mapHomologicalComplex (.up ℤ)).app K) n x)) =
    CohomologyClass.precomp ((singleFunctor C 0).map f)
      (HomComplex.homologyAddEquiv ((singleFunctor C 0).obj Z) K n
        (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).hom n x))
  rw [hx]
  simpa only [CohomologyClass.postcomp_id] using
    HomComplex.homologyAddEquiv_map ((singleFunctor C 0).map f) (𝟙 K) n
      (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).hom n x)

/-- The represented-cochain homology class of a closed morphism into degree `n`. -/
def representedCycleClass (Z : C) (K : CochainComplex C ℤ) (n : ℤ)
    (f : Z ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).obj K).homology n :=
  (singleCohomologyIso Z K n).inv
    (CohomologyClass.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf))

/-- The chart reads the original closed morphism as its native single-source class. -/
@[simp]
theorem representedCycleClass_read (Z : C) (K : CochainComplex C ℤ) (n : ℤ)
    (f : Z ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    (singleCohomologyIso Z K n).hom (representedCycleClass Z K n f hf) =
      CohomologyClass.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf) := by
  unfold representedCycleClass
  exact ConcreteCategory.congr_hom (singleCohomologyIso Z K n).inv_hom_id _

/-- The represented class vanishes exactly when the original morphism has a
primitive in the preceding degree. -/
theorem representedCycleClass_eq_zero_iff (Z : C) (K : CochainComplex C ℤ) (n : ℤ)
    (f : Z ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    representedCycleClass Z K n f hf = 0 ↔
      ∃ (b : Z ⟶ K.X (n - 1)), b ≫ K.d (n - 1) n = f := by
  have hzero : representedCycleClass Z K n f hf = 0 ↔
      CohomologyClass.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf) = 0 := by
    constructor
    · intro h
      have h' := congrArg (singleCohomologyIso Z K n).hom h
      simpa only [representedCycleClass_read, map_zero] using h'
    · intro h
      unfold representedCycleClass
      rw [h]
      exact map_zero _
  rw [hzero, CohomologyClass.mk_eq_zero_iff]
  exact Cocycle.fromSingleMk_mem_coboundaries_iff f (zero_add n) (n + 1) rfl hf
    (n - 1) (by omega)

end CategoryTheory.DerivedCoyoneda
