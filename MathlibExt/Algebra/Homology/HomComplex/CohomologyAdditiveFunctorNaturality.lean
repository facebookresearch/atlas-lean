/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyAdditiveFunctorMap

/-!
# Actual natural transformations on additive functor cohomology maps

A natural transformation between additive functors acts at the original
source and target complex components. Postcomposition of the mapped
class on one side equals precomposition on the other side. Native
cochain component composition and the original naturality square prove
the identity before any Ext reader or resolved-model condition is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open CochainComplex.HomComplex

namespace CochainComplex.HomComplex.CohomologyClass

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  {K L : CochainComplex C ℤ} {n : ℤ}

/-- Original natural-transformation components balance both additive functor class maps. -/
theorem mapAdditiveFunctor_natTrans (τ : F ⟶ G) (z : CohomologyClass K L n) :
    postcompMap ((τ.mapHomologicalComplex (.up ℤ)).app L) (mapAdditiveFunctor F K L n z) =
      precompMap ((τ.mapHomologicalComplex (.up ℤ)).app K) (mapAdditiveFunctor G K L n z) := by
  obtain ⟨z, rfl⟩ := z.mk_surjective
  simp only [mapAdditiveFunctor_mk, postcompMap_mk, precompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  ext p q hpq
  change ((z.1.map F).comp (Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app L))
      (add_zero n)).v p q hpq =
    ((Cochain.ofHom ((τ.mapHomologicalComplex (.up ℤ)).app K)).comp (z.1.map G)
      (zero_add n)).v p q hpq
  rw [Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q),
    Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq,
    Cochain.map_v, Cochain.ofHom_v, Cochain.ofHom_v, Cochain.map_v]
  change F.map (z.1.v p q hpq) ≫ τ.app (L.X q) =
    τ.app (K.X p) ≫ G.map (z.1.v p q hpq)
  exact τ.naturality _

end CochainComplex.HomComplex.CohomologyClass
