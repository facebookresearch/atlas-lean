/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.FunctorCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassComposition

/-!
# Actual all-degree Hom-complex cohomology maps of additive functors

Native cochain functor mapping carries original cocycles and their original
coboundary witnesses. The native quotient lift therefore gives an additive map
on the original cohomology classes. Source and target hom universes are separate;
neither preservation of homology by the base functor nor an expected quotient
isomorphism is assumed. Arbitrary coefficient transformations retain the actual
degree-zero composition square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    {E : Type uE} [Category.{vE} E] [Preadditive E]
    {K L : CochainComplex C ℤ} {n : ℤ}

namespace CohomologyClass

/-- **An additive functor maps the original cohomology quotient.**

The map is the native quotient descent of the mapped cocycle. Its well-definedness
uses the mapped original coboundary witness, not a new model.

Source: derived here.
-/
def functorMap (Φ : C ⥤ D) [Φ.Additive] :
    CohomologyClass K L n →+
      CohomologyClass ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n :=
  descAddMonoidHom
    ((mkAddMonoidHom ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n).comp
        (Cocycle.functorMapAddHom Φ K L n))
    (by
      intro x hx
      change mk (Cocycle.functorMap Φ x) = 0
      exact (mk_eq_zero_iff).2 (Cocycle.functorMap_mem_coboundaries Φ x hx))

/-- **The mapped class retains its actual cocycle representative.**

The original class \([x]\) maps to \([\Phi x]\) in the same integer degree.

Source: derived here.
-/
@[simp]
theorem functorMap_mk (Φ : C ⥤ D) [Φ.Additive] (x : Cocycle K L n) :
    functorMap Φ (mk x) = mk (Cocycle.functorMap Φ x) := rfl

/-- **Identity functors retain all original cohomology classes.**

Native quotient induction reduces this to identity cochain mapping.

Source: derived here.
-/
theorem functorMap_identity (x : CohomologyClass K L n) :
    functorMap (𝟭 C) x = x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [functorMap_mk]
  congr 1
  apply Subtype.ext
  exact Cochain.map_identity z.1

/-- **Composed additive functors retain the original two-step class map.**

Both representatives are \(\Psi(\Phi x)\). The source, intermediate and target
hom universes remain independent.

Source: derived here.
-/
theorem functorMap_composition (Φ : C ⥤ D) (Ψ : D ⥤ E) [Φ.Additive] [Ψ.Additive]
    (x : CohomologyClass K L n) :
    functorMap (Φ ⋙ Ψ) x = functorMap Ψ (functorMap Φ x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [functorMap_mk, functorMap_mk, functorMap_mk]
  congr 1
  apply Subtype.ext
  exact Cochain.map_composition Φ Ψ z.1

/-- **All-degree coefficient naturality retains the original class compositions.**

For arbitrary \(\eta:F\to G\), the class \(F[x]\) followed by the original
degree-zero coefficient class equals that coefficient class followed by \(G[x]\).
No coefficient invertibility or vanishing is required.

Source: derived here.
-/
theorem functorMap_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G)
    (x : CohomologyClass K L n) :
    comp (functorMap F x)
        (mk (Cocycle.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app L)))
        (add_zero n) =
      comp (mk (Cocycle.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app K)))
        (functorMap G x) (zero_add n) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [functorMap_mk, functorMap_mk, comp_mk, comp_mk]
  congr 1
  apply Subtype.ext
  exact Cochain.map_coefficient_naturality η z.1

end CohomologyClass

end CochainComplex.HomComplex

