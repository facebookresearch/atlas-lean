/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactWindowCompressionFunctor
public import MathlibExt.CategoryTheory.Limits.ComparisonNaturality

/-!
# Coefficient transformations on graded window compression

Let `F G : C ⥤ D` be additive functors preserving finite limits and colimits,
and let `α : F ⟶ G` be any natural transformation. Applying its five original
components to a native graded window induces a map between the two coefficient
compressions. The preserved first cokernel and last kernel charts give the
coefficient comparison square.

The construction retains the original middle component, is natural for window
maps and indexed diagrams, and preserves identity and composite coefficient
transformations. The first and last arrows may have different objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uJ vJ

namespace CategoryTheory.ShortComplex.ExactWindowCompression

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (S : ComposableArrows C 4) (hS : S.IsComplex)

local notation "SF" => compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS)
local notation "SG" => compressed ((G.mapComposableArrows 4).obj S) (mappedIsComplex G S hS)

/-- The five original coefficient components give the compressed map of
the native window transformation `whiskerLeft S α`. -/
def coefficientMap (α : F ⟶ G) : SF ⟶ SG :=
  map (Functor.whiskerLeft S α) (mappedIsComplex F S hS) (mappedIsComplex G S hS)

/-- The first cokernel projection retains the coefficient component at
the target of the original first arrow. -/
@[reassoc]
theorem coefficientMap_π (α : F ⟶ G) :
    cokernel.π (F.map (S.map' 0 1)) ≫ (coefficientMap F G S hS α).τ₁ =
      α.app (S.obj' 1) ≫ cokernel.π (G.map (S.map' 0 1)) :=
  cokernel.π_desc _ _ _

/-- The last kernel inclusion retains the coefficient component at
the source of the original last arrow. -/
@[reassoc]
theorem coefficientMap_ι (α : F ⟶ G) :
    (coefficientMap F G S hS α).τ₃ ≫ kernel.ι (G.map (S.map' 3 4)) =
      kernel.ι (F.map (S.map' 3 4)) ≫ α.app (S.obj' 3) :=
  kernel.lift_ι _ _ _

/-- The middle compressed comparison is the original coefficient component. -/
theorem coefficientMap_middle (α : F ⟶ G) :
    (coefficientMap F G S hS α).τ₂ = α.app (S.obj' 2) := rfl

/-- An arbitrary exact coefficient transformation commutes with the two
canonical window-compression comparisons, with distinct first and last arrows. -/
theorem comparison_coefficient_square (α : F ⟶ G) :
    (compressed S hS).mapNatTrans α ≫ (mapFunctorIso G S hS).hom =
      (mapFunctorIso F S hS).hom ≫ coefficientMap F G S hS α := by
  apply Hom.ext
  · change α.app (cokernel (S.map' 0 1)) ≫ (PreservesCokernel.iso G (S.map' 0 1)).hom =
      (PreservesCokernel.iso F (S.map' 0 1)).hom ≫
        cokernel.map (F.map (S.map' 0 1)) (G.map (S.map' 0 1))
          (α.app (S.obj' 0)) (α.app (S.obj' 1)) (α.naturality (S.map' 0 1))
    exact (PreservesCokernel.iso_naturality (F := F) (G := G)
      (S.map' 0 1) α).symm
  · change α.app (S.obj' 2) ≫ 𝟙 (G.obj (S.obj' 2)) =
      𝟙 (F.obj (S.obj' 2)) ≫ α.app (S.obj' 2)
    simp only [Category.comp_id, Category.id_comp]
  · change α.app (kernel (S.map' 3 4)) ≫ (PreservesKernel.iso G (S.map' 3 4)).hom =
      (PreservesKernel.iso F (S.map' 3 4)).hom ≫
        kernel.map (F.map (S.map' 3 4)) (G.map (S.map' 3 4))
          (α.app (S.obj' 3)) (α.app (S.obj' 4)) (α.naturality (S.map' 3 4))
    exact (PreservesKernel.iso_naturality (F := F) (G := G)
      (S.map' 3 4) α).symm

variable {S}

/-- Coefficient transformations commute with arbitrary original native
window maps through their five independent components. -/
theorem coefficientMap_naturality {T : ComposableArrows C 4} (φ : S ⟶ T)
    (hS : S.IsComplex) (hT : T.IsComplex) (α : F ⟶ G) :
    map ((F.mapComposableArrows 4).map φ) (mappedIsComplex F S hS) (mappedIsComplex F T hT) ≫
        coefficientMap F G T hT α =
      coefficientMap F G S hS α ≫
        map ((G.mapComposableArrows 4).map φ) (mappedIsComplex G S hS) (mappedIsComplex G T hT) := by
  unfold coefficientMap
  rw [map_comp, map_comp]
  rw [((Functor.whiskeringRight (Fin 5) C D).map α).naturality φ]

/-- The identity coefficient transformation gives the identity window map. -/
@[simp]
theorem coefficientMap_id (S : ComposableArrows C 4) (hS : S.IsComplex) :
    coefficientMap F F S hS (𝟙 F) =
      𝟙 (compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS)) := by
  unfold coefficientMap
  rw [Functor.whiskerLeft_id']
  exact map_id (mappedIsComplex F S hS)

variable (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Composition of coefficient transformations composes the same native
compressed window maps, without requiring invertibility of either transformation. -/
theorem coefficientMap_comp (S : ComposableArrows C 4) (hS : S.IsComplex)
    (α : F ⟶ G) (β : G ⟶ H) :
    coefficientMap F G S hS α ≫ coefficientMap G H S hS β =
      coefficientMap F H S hS (α ≫ β) := by
  unfold coefficientMap
  rw [map_comp, Functor.whiskerLeft_comp]

variable {J : Type uJ} [Category.{vJ} J]

/-- The original coefficient transformation acts on the coefficient image
of an indexed compressed diagram through native `mapNatTrans`. -/
def mappedDiagramCoefficient (α : F ⟶ G)
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) :
    diagram W hW ⋙ F.mapShortComplex ⟶ diagram W hW ⋙ G.mapShortComplex where
  app j := (compressed (W.obj j) (hW j)).mapNatTrans α
  naturality f := by
    apply Hom.ext
    · change F.map (map (W.map f) (hW _) (hW _)).τ₁ ≫
        α.app (compressed (W.obj _) (hW _)).X₁ =
      α.app (compressed (W.obj _) (hW _)).X₁ ≫
        G.map (map (W.map f) (hW _) (hW _)).τ₁
      exact α.naturality _
    · change F.map (map (W.map f) (hW _) (hW _)).τ₂ ≫
        α.app (compressed (W.obj _) (hW _)).X₂ =
      α.app (compressed (W.obj _) (hW _)).X₂ ≫
        G.map (map (W.map f) (hW _) (hW _)).τ₂
      exact α.naturality _
    · change F.map (map (W.map f) (hW _) (hW _)).τ₃ ≫
        α.app (compressed (W.obj _) (hW _)).X₃ =
      α.app (compressed (W.obj _) (hW _)).X₃ ≫
        G.map (map (W.map f) (hW _) (hW _)).τ₃
      exact α.naturality _

/-- The native postcomposition coefficient transformation gives its map
between the two actual indexed coefficient-window compressions. -/
def coefficientDiagramMap (α : F ⟶ G)
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) :
    diagram (W ⋙ F.mapComposableArrows 4) (fun j => mappedIsComplex F (W.obj j) (hW j)) ⟶
      diagram (W ⋙ G.mapComposableArrows 4) (fun j => mappedIsComplex G (W.obj j) (hW j)) :=
  diagramMap (Functor.whiskerLeft W ((Functor.whiskeringRight (Fin 5) C D).map α))
    (fun j => mappedIsComplex F (W.obj j) (hW j))
    (fun j => mappedIsComplex G (W.obj j) (hW j))

/-- Every indexed coefficient component is the actual compressed map of
`whiskerLeft` on that original graded window. -/
@[simp]
theorem coefficientDiagramMap_app (α : F ⟶ G)
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) (j : J) :
    (coefficientDiagramMap F G α W hW).app j = coefficientMap F G (W.obj j) (hW j) α := rfl

/-- The exact coefficient square holds over arbitrary indexed diagrams
of the original graded windows, with their canonical kernel/cokernel charts. -/
theorem diagram_coefficient_square (α : F ⟶ G)
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) :
    mappedDiagramCoefficient F G α W hW ≫ (mapFunctorDiagramIso G W hW).hom =
      (mapFunctorDiagramIso F W hW).hom ≫ coefficientDiagramMap F G α W hW := by
  apply NatTrans.ext
  funext j
  exact comparison_coefficient_square F G (W.obj j) (hW j) α

end CategoryTheory.ShortComplex.ExactWindowCompression
