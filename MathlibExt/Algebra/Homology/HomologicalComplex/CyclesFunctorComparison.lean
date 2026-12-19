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
# Coefficient-functor comparison for native cycles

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

/-- **The image of an original cycle is lifted to the native cycles of the mapped complex.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
The image of an original cycle is lifted to the native cycles of the mapped complex.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
def cyclesComparison (K : HomologicalComplex C c) :
    H.obj (K.cycles i) ⟶ ((H.mapHomologicalComplex c).obj K).cycles i :=
  ((H.mapHomologicalComplex c).obj K).liftCycles (H.map (K.iCycles i)) (c.next i) rfl
    (by
      change H.map (K.iCycles i) ≫ H.map (K.d i (c.next i)) = 0
      rw [← H.map_comp, iCycles_d, H.map_zero])

/-- **The comparison retains the image of the original native cycle inclusion.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
The comparison retains the image of the original native cycle inclusion.
\[ \iota_{HK}\circ\theta_K=H(\iota_K) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
@[reassoc (attr := simp)]
lemma cyclesComparison_iCycles (K : HomologicalComplex C c) :
    H.cyclesComparison c i K ≫ ((H.mapHomologicalComplex c).obj K).iCycles i =
      H.map (K.iCycles i) := by
  exact ((H.mapHomologicalComplex c).obj K).liftCycles_i _ _ _ _

/-- **The comparison commutes with the actual native map between two original complexes.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
The comparison commutes with the actual native map between two original complexes.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma cyclesComparison_naturality (K L : HomologicalComplex C c) (f : K ⟶ L) :
    H.map (cyclesMap f i) ≫ H.cyclesComparison c i L =
      H.cyclesComparison c i K ≫ cyclesMap ((H.mapHomologicalComplex c).map f) i := by
  apply (cancel_mono (((H.mapHomologicalComplex c).obj L).iCycles i)).1
  simp only [Category.assoc, cyclesComparison_iCycles, cyclesComparison_iCycles_assoc,
    cyclesMap_i]
  change H.map (cyclesMap f i) ≫ H.map (L.iCycles i) =
    H.map (K.iCycles i) ≫ H.map (f.f i)
  rw [← H.map_comp, cyclesMap_i, H.map_comp]

/-- **The actual coefficient-functor comparisons form a natural transformation.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
The actual coefficient-functor comparisons form a natural transformation.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
def cyclesFunctorComparison :
    cyclesFunctor C c i ⋙ H ⟶ H.mapHomologicalComplex c ⋙ cyclesFunctor D c i where
  app K := H.cyclesComparison c i K
  naturality f := H.cyclesComparison_naturality c i _ _ f

/-- **Changing the coefficient functor uses the original natural-transformation components.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
Changing the coefficient functor uses the original natural-transformation components.
The coefficient change is an arbitrary native natural transformation between zero-preserving
functors.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma cyclesComparison_natTrans {H' : C ⥤ D} [H'.PreservesZeroMorphisms]
    (γ : H ⟶ H') (K : HomologicalComplex C c) :
    γ.app (K.cycles i) ≫ H'.cyclesComparison c i K =
      H.cyclesComparison c i K ≫ cyclesMap ((γ.mapHomologicalComplex c).app K) i := by
  apply (cancel_mono (((H'.mapHomologicalComplex c).obj K).iCycles i)).1
  simp only [Category.assoc, cyclesComparison_iCycles, cyclesComparison_iCycles_assoc,
    cyclesMap_i]
  change γ.app (K.cycles i) ≫ H'.map (K.iCycles i) =
    H.map (K.iCycles i) ≫ γ.app (K.X i)
  exact (γ.naturality (K.iCycles i)).symm

/-- **Preserving the actual outgoing kernel suffices to make the original comparison
invertible.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
Preserving the actual outgoing kernel suffices to make the original comparison invertible.
Assume $H$ preserves the kernel of $d^K_{i,\operatorname{next}(i)}$.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma cyclesComparison_isIso_of_preservesKernel (K : HomologicalComplex C c)
    [PreservesLimit (parallelPair (K.d i (c.next i)) 0) H] :
    IsIso (H.cyclesComparison c i K) := by
  let s : KernelFork (K.d i (c.next i)) :=
    KernelFork.ofι (K.iCycles i) (K.iCycles_d i (c.next i))
  let hs : IsLimit s := K.cyclesIsKernel rfl
  let L := (H.mapHomologicalComplex c).obj K
  let t : KernelFork (H.map (K.d i (c.next i))) :=
    KernelFork.ofι (L.iCycles i) (by
      change L.iCycles i ≫ L.d i (c.next i) = 0
      exact L.iCycles_d i (c.next i))
  let ht : IsLimit t := L.cyclesIsKernel rfl
  let hmap : IsLimit (s.map H) := s.mapIsLimit hs H
  let e : H.obj (K.cycles i) ≅ L.cycles i := hmap.conePointUniqueUpToIso ht
  have he : e.hom ≫ L.iCycles i = H.map (K.iCycles i) :=
    IsLimit.conePointUniqueUpToIso_hom_comp hmap ht WalkingParallelPair.zero
  have heq : e.hom = H.cyclesComparison c i K := by
    apply (cancel_mono (L.iCycles i)).1
    rw [he, cyclesComparison_iCycles]
  rw [← heq]
  infer_instance

/-- **Finite-limit preservation earns the isomorphism of the actual comparison transformation.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
Finite-limit preservation earns the isomorphism of the actual comparison transformation.
Here `H` preserves finite limits, which earns each actual outgoing-kernel comparison.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma cyclesFunctorComparison_isIso [PreservesFiniteLimits H] :
    IsIso (H.cyclesFunctorComparison c i) := by
  letI : ∀ K, IsIso ((H.cyclesFunctorComparison c i).app K) := fun K =>
    H.cyclesComparison_isIso_of_preservesKernel c i K
  exact NatIso.isIso_of_isIso_app _

/-- **The identity coefficient comparison uses the original native identity-complex transport.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
The identity coefficient comparison uses the original native identity-complex transport.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma cyclesComparison_id (K : HomologicalComplex C c) :
    (𝟭 C).cyclesComparison c i K ≫
        cyclesMap ((Functor.mapHomologicalComplexIdIso C c).hom.app K) i = 𝟙 _ := by
  apply (cancel_mono (K.iCycles i)).1
  simp only [Category.assoc, cyclesMap_i, cyclesComparison_iCycles_assoc]
  change K.iCycles i ≫ 𝟙 _ = 𝟙 _ ≫ K.iCycles i
  simp only [Category.comp_id, Category.id_comp]

/-- **Successive coefficient comparisons use the actual inverse of the native composition Iso.**
Let C,D have zero morphisms and native homology. H:C⥤D preserves zero morphisms; HK is the
native mapped complex. For any shape and degree i, Z_i K is the outgoing kernel with inclusion
ι_K.
Successive coefficient comparisons use the actual inverse of the native composition Iso.
Composition uses the actual native mapped-complex composition isomorphism in the displayed
direction.
\[ H(Z_iK)\longrightarrow Z_i(HK) \]
**Source:** Derived here from native lifts, descents and kernel/cokernel maps.
-/
lemma cyclesComparison_comp {E : Type*} [Category E] [HasZeroMorphisms E]
    [CategoryWithHomology E] (G : D ⥤ E) [G.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) :
    G.map (H.cyclesComparison c i K) ≫
        G.cyclesComparison c i ((H.mapHomologicalComplex c).obj K) =
      (H ⋙ G).cyclesComparison c i K ≫
        cyclesMap ((Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ G)) c).inv.app K) i := by
  apply (cancel_mono
    (((G.mapHomologicalComplex c).obj ((H.mapHomologicalComplex c).obj K)).iCycles i)).1
  simp only [Category.assoc, cyclesComparison_iCycles, cyclesComparison_iCycles_assoc,
    cyclesMap_i]
  change G.map (H.cyclesComparison c i K) ≫
      G.map (((H.mapHomologicalComplex c).obj K).iCycles i) =
    G.map (H.map (K.iCycles i)) ≫ 𝟙 _
  rw [← G.map_comp, cyclesComparison_iCycles, Category.comp_id]

end CategoryTheory.Functor
