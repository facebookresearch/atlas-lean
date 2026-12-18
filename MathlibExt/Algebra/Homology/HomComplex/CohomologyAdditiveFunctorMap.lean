/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassComposition

/-!
# Native Hom-complex cohomology under an additive functor

The existing native cochain functor map commutes with the original
differential. It therefore maps native cocycles and their actual
coboundaries, giving an additive map on the same cohomology quotient.
Original precomposition, postcomposition and native cocycle products
retain their degree components through this map.

Only an additive functor between preadditive categories is used.
No exactness, resolved-object preservation or replacement Hom-complex
or cohomology object is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ) (n : ℤ)

/-- The existing cochain map gives an actual additive map of native cocycles. -/
def Cocycle.mapAdditiveFunctor :
    Cocycle K L n →+ Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun z := Cocycle.mk (z.1.map F) (n + 1) rfl (by
    rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])
  map_zero' := by
    apply Cocycle.ext
    change (0 : Cochain K L n).map F = 0
    exact Cochain.map_zero K L n F
  map_add' z z' := by
    apply Cocycle.ext
    change (z.1 + z'.1).map F = z.1.map F + z'.1.map F
    exact Cochain.map_add z.1 z'.1 F

/-- The native mapped cocycle has exactly the original mapped cochain. -/
theorem Cocycle.mapAdditiveFunctor_coe (z : Cocycle K L n) :
    (Cocycle.mapAdditiveFunctor F K L n z).1 = z.1.map F := rfl

namespace CohomologyClass

/-- Additive functor mapping descends through the original native coboundary quotient. -/
def mapAdditiveFunctor :
    CohomologyClass K L n →+ CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n :=
  descAddMonoidHom
    ((mkAddMonoidHom ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n).comp
        (Cocycle.mapAdditiveFunctor F K L n)) (by
    rintro z ⟨m, hm, β, hβ⟩
    change mk (Cocycle.mapAdditiveFunctor F K L n z) = 0
    rw [mk_eq_zero_iff]
    refine ⟨m, hm, β.map F, ?_⟩
    change δ m n (β.map F) = z.1.map F
    rw [δ_map, hβ])

/-- Actual functor mapping retains the original native cocycle representative. -/
@[simp]
theorem mapAdditiveFunctor_mk (z : Cocycle K L n) :
    mapAdditiveFunctor F K L n (mk z) = mk (Cocycle.mapAdditiveFunctor F K L n z) := rfl

variable {K L n} {K' L' M : CochainComplex C ℤ}

/-- Native source-complex maps retain their original functor image on cohomology. -/
theorem mapAdditiveFunctor_precomp (f : K' ⟶ K) (z : CohomologyClass K L n) :
    mapAdditiveFunctor F K' L n (precompMap f z) =
      precompMap ((F.mapHomologicalComplex (.up ℤ)).map f) (mapAdditiveFunctor F K L n z) := by
  obtain ⟨z, rfl⟩ := z.mk_surjective
  simp only [precompMap_mk, mapAdditiveFunctor_mk]
  apply congrArg mk
  apply Cocycle.ext
  change ((Cochain.ofHom f).comp z.1 (zero_add n)).map F =
    (Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map f)).comp
      (z.1.map F) (zero_add n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- Native target-complex maps retain their original functor image on cohomology. -/
theorem mapAdditiveFunctor_postcomp (g : L ⟶ L') (z : CohomologyClass K L n) :
    mapAdditiveFunctor F K L' n (postcompMap g z) =
      postcompMap ((F.mapHomologicalComplex (.up ℤ)).map g) (mapAdditiveFunctor F K L n z) := by
  obtain ⟨z, rfl⟩ := z.mk_surjective
  simp only [postcompMap_mk, mapAdditiveFunctor_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (z.1.comp (Cochain.ofHom g) (add_zero n)).map F =
    (z.1.map F).comp (Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map g)) (add_zero n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- Original native cohomology products retain all their mapped degree components. -/
theorem mapAdditiveFunctor_comp {a b c : ℤ} (h : a + b = c)
    (z : CohomologyClass K L a) (z' : CohomologyClass L M b) :
    mapAdditiveFunctor F K M c (comp z z' h) =
      comp (mapAdditiveFunctor F K L a z) (mapAdditiveFunctor F L M b z') h := by
  obtain ⟨z, rfl⟩ := z.mk_surjective
  obtain ⟨z', rfl⟩ := z'.mk_surjective
  simp only [comp_mk, mapAdditiveFunctor_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (z.1.comp z'.1 h).map F = (z.1.map F).comp (z'.1.map F) h
  exact Cochain.map_comp z.1 z'.1 h F

end CohomologyClass

end CochainComplex.HomComplex
