/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Maps of homogeneous cohomology classes

Precomposition, postcomposition and an additive functor act on the native
cohomology classes of an unbounded Hom complex. The maps are induced by the
corresponding native cochain maps: each sends coboundaries to coboundaries.

Functor transport is available for arbitrary preadditive categories with
independent object and morphism universes. It requires no preservation of
limits, colimits or homology. The formulas on cocycle representatives describe
the two variances, composition and compatibility with coefficient functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v u' v' u'' v''

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {E : Type u''} [Category.{v''} E] [Preadditive E]
  {K K' K'' L L' L'' : CochainComplex C ℤ} {n : ℤ}

namespace Cocycle

/-- Precomposition by a cochain map is additive on homogeneous cocycles. -/
def precompAddHom (f : K' ⟶ K) : Cocycle K L n →+ Cocycle K' L n where
  toFun z := z.precomp f
  map_zero' := by apply Cocycle.ext; simp [Cocycle.precomp]
  map_add' z w := by apply Cocycle.ext; simp [Cocycle.precomp]

/-- Postcomposition by a cochain map is additive on homogeneous cocycles. -/
def postcompAddHom (g : L ⟶ L') : Cocycle K L n →+ Cocycle K L' n where
  toFun z := z.postcomp g
  map_zero' := by apply Cocycle.ext; simp [Cocycle.postcomp]
  map_add' z w := by apply Cocycle.ext; simp [Cocycle.postcomp]

/-- Apply an additive functor to the components of a native cocycle. -/
def mapFunctor (F : C ⥤ D) [F.Additive] (z : Cocycle K L n) :
    Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n :=
  Cocycle.mk (z.val.map F) (n + 1) rfl (by
    rw [δ_map, z.δ_eq_zero]
    simp)

@[simp]
theorem mapFunctor_coe (F : C ⥤ D) [F.Additive] (z : Cocycle K L n) :
    (z.mapFunctor F).val = z.val.map F := rfl

/-- The componentwise additive-functor map on cocycles. -/
def mapFunctorAddHom (F : C ⥤ D) [F.Additive] :
    Cocycle K L n →+
      Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun z := z.mapFunctor F
  map_zero' := by apply Cocycle.ext; simp
  map_add' z w := by apply Cocycle.ext; simp

/-- A precomposed coboundary has the precomposed cochain as a primitive. -/
theorem precomp_mem_coboundaries (f : K' ⟶ K) {z : Cocycle K L n}
    (hz : z ∈ coboundaries K L n) : z.precomp f ∈ coboundaries K' L n := by
  obtain ⟨m, hm, b, hb⟩ := hz
  refine ⟨m, hm, (Cochain.ofHom f).comp b (zero_add m), ?_⟩
  change δ m n ((Cochain.ofHom f).comp b (zero_add m)) =
    (Cochain.ofHom f).comp z.val (zero_add n)
  rw [δ_ofHom_comp, hb]

/-- A postcomposed coboundary has the postcomposed cochain as a primitive. -/
theorem postcomp_mem_coboundaries (g : L ⟶ L') {z : Cocycle K L n}
    (hz : z ∈ coboundaries K L n) : z.postcomp g ∈ coboundaries K L' n := by
  obtain ⟨m, hm, b, hb⟩ := hz
  refine ⟨m, hm, b.comp (Cochain.ofHom g) (add_zero m), ?_⟩
  change δ m n (b.comp (Cochain.ofHom g) (add_zero m)) =
    z.val.comp (Cochain.ofHom g) (add_zero n)
  rw [δ_comp_ofHom, hb]

/-- Functor transport sends a chosen primitive to a primitive of the image. -/
theorem mapFunctor_mem_coboundaries (F : C ⥤ D) [F.Additive]
    {z : Cocycle K L n} (hz : z ∈ coboundaries K L n) :
    z.mapFunctor F ∈
      coboundaries ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n := by
  obtain ⟨m, hm, b, hb⟩ := hz
  refine ⟨m, hm, b.map F, ?_⟩
  change δ m n (b.map F) = z.val.map F
  rw [δ_map, hb]

@[simp]
theorem mapFunctor_precomp (F : C ⥤ D) [F.Additive]
    (f : K' ⟶ K) (z : Cocycle K L n) :
    (z.precomp f).mapFunctor F =
      (z.mapFunctor F).precomp ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  apply Cocycle.ext
  change ((Cochain.ofHom f).comp z.val (zero_add n)).map F =
    (Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map f)).comp
      (z.val.map F) (zero_add n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

@[simp]
theorem mapFunctor_postcomp (F : C ⥤ D) [F.Additive]
    (g : L ⟶ L') (z : Cocycle K L n) :
    (z.postcomp g).mapFunctor F =
      (z.mapFunctor F).postcomp ((F.mapHomologicalComplex (.up ℤ)).map g) := by
  apply Cocycle.ext
  change (z.val.comp (Cochain.ofHom g) (add_zero n)).map F =
    (z.val.map F).comp (Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map g))
      (add_zero n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

end Cocycle

namespace CohomologyClass

/-- The map of native cohomology classes induced by precomposition. -/
def precomp (f : K' ⟶ K) : CohomologyClass K L n →+ CohomologyClass K' L n :=
  descAddMonoidHom
    ((mkAddMonoidHom K' L n).comp (Cocycle.precompAddHom f)) (by
      intro z hz
      change mk (z.precomp f) = 0
      exact mk_eq_zero_iff.2 (Cocycle.precomp_mem_coboundaries f hz))

/-- The map of native cohomology classes induced by postcomposition. -/
def postcomp (g : L ⟶ L') : CohomologyClass K L n →+ CohomologyClass K L' n :=
  descAddMonoidHom
    ((mkAddMonoidHom K L' n).comp (Cocycle.postcompAddHom g)) (by
      intro z hz
      change mk (z.postcomp g) = 0
      exact mk_eq_zero_iff.2 (Cocycle.postcomp_mem_coboundaries g hz))

/-- Additive functor transport of native Hom-complex cohomology classes. -/
def mapFunctor (F : C ⥤ D) [F.Additive] :
    CohomologyClass K L n →+
      CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n :=
  descAddMonoidHom
    ((mkAddMonoidHom _ _ n).comp (Cocycle.mapFunctorAddHom F)) (by
      intro z hz
      change mk (z.mapFunctor F) = 0
      exact mk_eq_zero_iff.2 (Cocycle.mapFunctor_mem_coboundaries F hz))

@[simp]
theorem precomp_mk (f : K' ⟶ K) (z : Cocycle K L n) :
    precomp f (mk z) = mk (z.precomp f) := rfl

@[simp]
theorem postcomp_mk (g : L ⟶ L') (z : Cocycle K L n) :
    postcomp g (mk z) = mk (z.postcomp g) := rfl

@[simp]
theorem mapFunctor_mk (F : C ⥤ D) [F.Additive] (z : Cocycle K L n) :
    mapFunctor F (mk z) = mk (z.mapFunctor F) := rfl

@[simp]
theorem precomp_id (x : CohomologyClass K L n) : precomp (𝟙 K) x = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [precomp_mk]
  congr 1
  apply Cocycle.ext
  simp [Cocycle.precomp]

@[simp]
theorem postcomp_id (x : CohomologyClass K L n) : postcomp (𝟙 L) x = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [postcomp_mk]
  congr 1
  apply Cocycle.ext
  simp [Cocycle.postcomp]

/-- Consecutive precompositions occur in contravariant order. -/
theorem precomp_comp (f : K' ⟶ K) (f' : K'' ⟶ K')
    (x : CohomologyClass K L n) :
    precomp f' (precomp f x) = precomp (f' ≫ f) x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [precomp_mk]
  congr 1
  apply Cocycle.ext
  ext p q hpq
  simp [Cocycle.precomp, Category.assoc]

/-- Consecutive postcompositions occur in covariant order. -/
theorem postcomp_comp (g : L ⟶ L') (g' : L' ⟶ L'')
    (x : CohomologyClass K L n) :
    postcomp g' (postcomp g x) = postcomp (g ≫ g') x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [postcomp_mk]
  congr 1
  apply Cocycle.ext
  ext p q hpq
  simp [Cocycle.postcomp, Category.assoc]

/-- The two variances commute on cohomology classes. -/
theorem precomp_postcomp (f : K' ⟶ K) (g : L ⟶ L')
    (x : CohomologyClass K L n) :
    precomp f (postcomp g x) = postcomp g (precomp f x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [precomp_mk, postcomp_mk]
  congr 1
  apply Cocycle.ext
  ext p q hpq
  simp [Cocycle.precomp, Cocycle.postcomp, Category.assoc]

/-- Functor transport is natural in the contravariant complex input. -/
theorem mapFunctor_precomp (F : C ⥤ D) [F.Additive]
    (f : K' ⟶ K) (x : CohomologyClass K L n) :
    mapFunctor F (precomp f x) =
      precomp ((F.mapHomologicalComplex (.up ℤ)).map f) (mapFunctor F x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [precomp_mk, mapFunctor_mk, Cocycle.mapFunctor_precomp]

/-- Functor transport is natural in the covariant complex input. -/
theorem mapFunctor_postcomp (F : C ⥤ D) [F.Additive]
    (g : L ⟶ L') (x : CohomologyClass K L n) :
    mapFunctor F (postcomp g x) =
      postcomp ((F.mapHomologicalComplex (.up ℤ)).map g) (mapFunctor F x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [postcomp_mk, mapFunctor_mk, Cocycle.mapFunctor_postcomp]

@[simp]
theorem mapFunctor_id (x : CohomologyClass K L n) :
    mapFunctor (𝟭 C) x = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [mapFunctor_mk]
  congr 1
  apply Cocycle.ext
  ext p q hpq
  rfl

/-- Applying two additive functors agrees with applying their composite. -/
theorem mapFunctor_comp (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] (x : CohomologyClass K L n) :
    mapFunctor G (mapFunctor F x) = mapFunctor (F ⋙ G) x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [mapFunctor_mk]
  congr 1
  apply Cocycle.ext
  ext p q hpq
  rfl

end CohomologyClass
end CochainComplex.HomComplex
