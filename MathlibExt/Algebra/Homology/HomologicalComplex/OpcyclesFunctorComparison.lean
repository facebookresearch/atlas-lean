/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual incoming-cokernel comparison under a coefficient functor

**Mathematical context.**
The ambient categories carry the native zero morphisms and homology objects required by the
displayed functors. Complex shapes and degrees are arbitrary, including self-loops. Singles use
a native zero object; cycles are outgoing kernels and opcycles are incoming cokernels.

The local preservation assumptions in the statements apply only to their actual chosen kernel,
cokernel, limit or colimit diagrams; no ambient completeness is required.

**Source:** Derived here from Mathlib’s native constructors and universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

universe u v w h a

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]
variable {D : Type w} [Category.{h} D] [HasZeroMorphisms D] [CategoryWithHomology D]
variable (H : C ⥤ D) [H.PreservesZeroMorphisms]
variable {ι : Type a} (c : ComplexShape ι) (i : ι)

/-- **Descend the image of the original projection through the actual incoming cokernel.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
Descend the image of the original projection through the actual incoming cokernel.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
def opcyclesComparison (K : HomologicalComplex C c) :
    ((H.mapHomologicalComplex c).obj K).opcycles i ⟶ H.obj (K.opcycles i) :=
  ((H.mapHomologicalComplex c).obj K).descOpcycles (H.map (K.pOpcycles i)) (c.prev i) rfl
    (by
      change H.map (K.d (c.prev i) i) ≫ H.map (K.pOpcycles i) = 0
      rw [← H.map_comp, d_pOpcycles, H.map_zero])

/-- **The comparison keeps the image of the actual incoming projection.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
The comparison keeps the image of the actual incoming projection.
\[ \psi_K\circ p_{HK}=H(p_K) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
@[reassoc (attr := simp)]
lemma pOpcycles_opcyclesComparison (K : HomologicalComplex C c) :
    ((H.mapHomologicalComplex c).obj K).pOpcycles i ≫ H.opcyclesComparison c i K =
      H.map (K.pOpcycles i) := by
  exact ((H.mapHomologicalComplex c).obj K).p_descOpcycles _ _ _ _

/-- **The comparison is natural for the actual original complex map.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
The comparison is natural for the actual original complex map.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma opcyclesComparison_naturality (K L : HomologicalComplex C c) (f : K ⟶ L) :
    opcyclesMap ((H.mapHomologicalComplex c).map f) i ≫ H.opcyclesComparison c i L =
      H.opcyclesComparison c i K ≫ H.map (opcyclesMap f i) := by
  apply (cancel_epi (((H.mapHomologicalComplex c).obj K).pOpcycles i)).1
  simp only [Category.assoc, p_opcyclesMap_assoc, pOpcycles_opcyclesComparison,
    pOpcycles_opcyclesComparison_assoc]
  change H.map (f.f i) ≫ H.map (L.pOpcycles i) =
    H.map (K.pOpcycles i) ≫ H.map (opcyclesMap f i)
  rw [← H.map_comp, ← H.map_comp, p_opcyclesMap]

/-- **The original descents form the actual natural transformation of opcycles functors.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
The original descents form the actual natural transformation of opcycles functors.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
def opcyclesFunctorComparison :
    H.mapHomologicalComplex c ⋙ opcyclesFunctor D c i ⟶ opcyclesFunctor C c i ⋙ H where
  app K := H.opcyclesComparison c i K
  naturality f := H.opcyclesComparison_naturality c i _ _ f

/-- **Coefficient-functor naturality retains the original components on incoming quotients.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
Coefficient-functor naturality retains the original components on incoming quotients.
The coefficient change is an arbitrary native natural transformation between zero-preserving
functors.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma opcyclesComparison_natTrans {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    (γ : H ⟶ H') (K : HomologicalComplex C c) :
    opcyclesMap ((γ.mapHomologicalComplex c).app K) i ≫ H'.opcyclesComparison c i K =
      H.opcyclesComparison c i K ≫ γ.app (K.opcycles i) := by
  apply (cancel_epi (((H.mapHomologicalComplex c).obj K).pOpcycles i)).1
  simp only [Category.assoc, p_opcyclesMap_assoc, pOpcycles_opcyclesComparison,
    pOpcycles_opcyclesComparison_assoc]
  change γ.app (K.X i) ≫ H'.map (K.pOpcycles i) =
    H.map (K.pOpcycles i) ≫ γ.app (K.opcycles i)
  exact (γ.naturality (K.pOpcycles i)).symm

/-- **Preservation of the actual incoming cokernel earns the comparison isomorphism.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
Preservation of the actual incoming cokernel earns the comparison isomorphism.
Assume $H$ preserves the cokernel of $d^K_{\operatorname{prev}(i),i}$.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma opcyclesComparison_isIso_of_preservesCokernel (K : HomologicalComplex C c)
    [PreservesColimit (parallelPair (K.d (c.prev i) i) 0) H] :
    IsIso (H.opcyclesComparison c i K) := by
  let s : CokernelCofork (K.d (c.prev i) i) :=
    CokernelCofork.ofπ (K.pOpcycles i) (K.d_pOpcycles (c.prev i) i)
  let hs : IsColimit s := K.opcyclesIsCokernel rfl
  let L := (H.mapHomologicalComplex c).obj K
  let t : CokernelCofork (H.map (K.d (c.prev i) i)) :=
    CokernelCofork.ofπ (L.pOpcycles i) (by
      change L.d (c.prev i) i ≫ L.pOpcycles i = 0
      exact L.d_pOpcycles (c.prev i) i)
  let ht : IsColimit t := L.opcyclesIsCokernel rfl
  let hmap : IsColimit (s.map H) := s.mapIsColimit hs H
  let e : L.opcycles i ≅ H.obj (K.opcycles i) := ht.coconePointUniqueUpToIso hmap
  have he : L.pOpcycles i ≫ e.hom = H.map (K.pOpcycles i) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom ht hmap WalkingParallelPair.one
  have heq : e.hom = H.opcyclesComparison c i K := by
    apply (cancel_epi (L.pOpcycles i)).1
    rw [he, pOpcycles_opcyclesComparison]
  rw [← heq]
  infer_instance

/-- **Finite-colimit preservation earns the actual natural-transformation isomorphism.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
Finite-colimit preservation earns the actual natural-transformation isomorphism.
Here `H` preserves finite colimits, which earns each actual incoming-cokernel comparison.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma opcyclesFunctorComparison_isIso [PreservesFiniteColimits H] :
    IsIso (H.opcyclesFunctorComparison c i) := by
  letI : ∀ K, IsIso ((H.opcyclesFunctorComparison c i).app K) := fun K =>
    H.opcyclesComparison_isIso_of_preservesCokernel c i K
  exact NatIso.isIso_of_isIso_app _

/-- **The identity incoming comparison is the opcycles map of the actual identity-complex Iso.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
The identity incoming comparison is the opcycles map of the actual identity-complex Iso.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma opcyclesComparison_id (K : HomologicalComplex C c) :
    (𝟭 C).opcyclesComparison c i K =
      opcyclesMap ((Functor.mapHomologicalComplexIdIso C c).hom.app K) i := by
  apply (cancel_epi ((((𝟭 C).mapHomologicalComplex c).obj K).pOpcycles i)).1
  rw [pOpcycles_opcyclesComparison, p_opcyclesMap]
  change K.pOpcycles i = 𝟙 _ ≫ K.pOpcycles i
  rw [Category.id_comp]

/-- **Successive incoming comparisons use the actual forward native composition Iso.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
mapped complex. For any shape and degree i, Q_i K is the incoming cokernel with projection p_K.
Successive incoming comparisons use the actual forward native composition Iso.
Composition uses the actual native mapped-complex composition isomorphism in the displayed
direction.
\[ Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma opcyclesComparison_comp {E : Type*} [Category E] [HasZeroMorphisms E]
    [CategoryWithHomology E] (G : D ⥤ E) [G.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) :
    G.opcyclesComparison c i ((H.mapHomologicalComplex c).obj K) ≫
        G.map (H.opcyclesComparison c i K) =
      opcyclesMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).hom.app K) i ≫
        (H ⋙ G).opcyclesComparison c i K := by
  apply (cancel_epi
    (((G.mapHomologicalComplex c).obj ((H.mapHomologicalComplex c).obj K)).pOpcycles i)).1
  simp only [Category.assoc, pOpcycles_opcyclesComparison_assoc,
    p_opcyclesMap_assoc, pOpcycles_opcyclesComparison]
  change G.map (((H.mapHomologicalComplex c).obj K).pOpcycles i) ≫
      G.map (H.opcyclesComparison c i K) =
    𝟙 _ ≫ G.map (H.map (K.pOpcycles i))
  rw [← G.map_comp, pOpcycles_opcyclesComparison, Category.id_comp]

end CategoryTheory.Functor
