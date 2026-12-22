/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactWindowCompression
public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompressionExactFunctor

/-!
# Exact coefficient transport of graded window compression

An additive functor preserving finite limits and colimits carries a graded
window compression to the compression of its coefficient images. The first
cokernel and last kernel comparisons use their respective original arrows;
these arrows need not have the same source or target.

The comparison preserves the middle object and is natural for all native
window maps and indexed families. Its cyclic specialization is the existing
exact-functor comparison of cyclic compression.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uJ vJ

namespace CategoryTheory.ShortComplex.ExactWindowCompression

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Applying the coefficient functor preserves the original zero composites
of the graded window. -/
theorem mappedIsComplex (S : ComposableArrows C 4) (hS : S.IsComplex) :
    ((F.mapComposableArrows 4).obj S).IsComplex where
  zero i hi := by
    change F.map (S.map' i (i + 1)) ≫ F.map (S.map' (i + 1) (i + 2)) = 0
    rw [← F.map_comp, hS.zero i hi, F.map_zero]

variable (S : ComposableArrows C 4) (hS : S.IsComplex)

/-- The canonical coefficient comparison uses the preserved first cokernel,
the identity on the original middle object, and the preserved last kernel. -/
def mapFunctorIso : (compressed S hS).map F ≅
    compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS) :=
  ShortComplex.isoMk (PreservesCokernel.iso F (S.map' 0 1))
    (Iso.refl (F.obj (S.obj' 2))) (PreservesKernel.iso F (S.map' 3 4)) (by
      apply (cancel_epi (F.map (cokernel.π (S.map' 0 1)))).1
      simp only [Category.assoc, PreservesCokernel.π_iso_hom_assoc,
        cokernel.π_desc, Category.comp_id]
      rw [← F.map_comp, cokernel.π_desc]) (by
      apply (cancel_mono (kernel.ι (F.map (S.map' 3 4)))).1
      simp only [Category.assoc, Category.id_comp, kernel.lift_ι,
        PreservesKernel.iso_hom, kernelComparison_comp_ι]
      rw [← F.map_comp, kernel.lift_ι])

/-- The middle comparison retains the identity of the mapped original object. -/
theorem mapFunctorIso_middle :
    (mapFunctorIso F S hS).hom.τ₂ = 𝟙 (F.obj (S.obj' 2)) := rfl

/-- The first cokernel projection commutes with the coefficient comparison. -/
@[reassoc]
theorem mapFunctorIso_π :
    F.map (cokernel.π (S.map' 0 1)) ≫ (mapFunctorIso F S hS).hom.τ₁ =
      cokernel.π (F.map (S.map' 0 1)) :=
  PreservesCokernel.π_iso_hom F (S.map' 0 1)

/-- The last kernel inclusion commutes with the coefficient comparison. -/
@[reassoc]
theorem mapFunctorIso_ι :
    (mapFunctorIso F S hS).hom.τ₃ ≫ kernel.ι (F.map (S.map' 3 4)) =
      F.map (kernel.ι (S.map' 3 4)) := by
  change (PreservesKernel.iso F (S.map' 3 4)).hom ≫ kernel.ι _ = _
  rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]

variable {S} {T : ComposableArrows C 4}

/-- Exact coefficient transport commutes with native graded-window maps,
including their four independent endpoint components. -/
theorem mapFunctorIso_naturality (φ : S ⟶ T) (hS : S.IsComplex) (hT : T.IsComplex) :
    F.mapShortComplex.map (map φ hS hT) ≫ (mapFunctorIso F T hT).hom =
      (mapFunctorIso F S hS).hom ≫
        map ((F.mapComposableArrows 4).map φ) (mappedIsComplex F S hS) (mappedIsComplex F T hT) := by
  apply Hom.ext
  · change F.map (cokernel.map (S.map' 0 1) (T.map' 0 1)
        (app' φ 0) (app' φ 1) (naturality' φ 0 1)) ≫
      (PreservesCokernel.iso F (T.map' 0 1)).hom =
      (PreservesCokernel.iso F (S.map' 0 1)).hom ≫
        cokernel.map (F.map (S.map' 0 1)) (F.map (T.map' 0 1))
          (F.map (app' φ 0)) (F.map (app' φ 1))
          (by rw [← F.map_comp, naturality' φ 0 1, F.map_comp])
    apply (cancel_mono (PreservesCokernel.iso F (T.map' 0 1)).inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h : cokernel.map (F.map (S.map' 0 1)) (F.map (T.map' 0 1))
        (F.map (app' φ 0)) (F.map (app' φ 1))
        (by rw [← F.map_comp, naturality' φ 0 1, F.map_comp]) ≫
        (PreservesCokernel.iso F (T.map' 0 1)).inv =
      (PreservesCokernel.iso F (S.map' 0 1)).inv ≫ F.map
        (cokernel.map (S.map' 0 1) (T.map' 0 1) (app' φ 0) (app' φ 1) (naturality' φ 0 1)) := by
      simpa only [PreservesCokernel.iso_inv] using
        cokernel_map_comp_cokernelComparison (f := S.map' 0 1) (G := F)
          (T.map' 0 1) (app' φ 0) (app' φ 1) (naturality' φ 0 1)
    rw [h]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · change F.map (app' φ 2) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (app' φ 2)
    simp only [Category.comp_id, Category.id_comp]
  · change F.map (kernel.map (S.map' 3 4) (T.map' 3 4)
        (app' φ 3) (app' φ 4) (naturality' φ 3 4)) ≫
      (PreservesKernel.iso F (T.map' 3 4)).hom =
      (PreservesKernel.iso F (S.map' 3 4)).hom ≫
        kernel.map (F.map (S.map' 3 4)) (F.map (T.map' 3 4))
          (F.map (app' φ 3)) (F.map (app' φ 4))
          (by rw [← F.map_comp, naturality' φ 3 4, F.map_comp])
    simpa only [PreservesKernel.iso_hom] using
      (kernelComparison_comp_kernel_map (f := S.map' 3 4) (G := F)
        (T.map' 3 4) (app' φ 3) (app' φ 4) (naturality' φ 3 4)).symm

/-- Original exactness of the graded window gives short exactness of its
coefficient-image compression through the canonical comparison. -/
theorem shortExact_mapped (S : ComposableArrows C 4) (hS : S.IsComplex) (hE : S.Exact) :
    (compressed ((F.mapComposableArrows 4).obj S) (mappedIsComplex F S hS)).ShortExact :=
  ShortComplex.shortExact_of_iso (mapFunctorIso F S hS)
    ((shortExact S hS hE).map_of_exact F)

/-- Exact coefficient transport of compressed indexed windows is a natural
isomorphism with the compression of the same mapped native windows. -/
def mapFunctorDiagramIso {J : Type uJ} [Category.{vJ} J]
    (W : J ⥤ ComposableArrows C 4) (hW : ∀ j, (W.obj j).IsComplex) :
    diagram W hW ⋙ F.mapShortComplex ≅
      diagram (W ⋙ F.mapComposableArrows 4) (fun j => mappedIsComplex F (W.obj j) (hW j)) :=
  NatIso.ofComponents (fun j => mapFunctorIso F (W.obj j) (hW j))
    (fun f => mapFunctorIso_naturality F (W.map f) (hW _) (hW _))

/-- The exact coefficient comparison is natural for transformations of
graded window diagrams, retaining every original endpoint component. -/
theorem mapFunctorDiagramIso_naturality {J : Type uJ} [Category.{vJ} J]
    {W V : J ⥤ ComposableArrows C 4} (α : W ⟶ V)
    (hW : ∀ j, (W.obj j).IsComplex) (hV : ∀ j, (V.obj j).IsComplex) :
    Functor.whiskerRight (diagramMap α hW hV) F.mapShortComplex ≫
        (mapFunctorDiagramIso F V hV).hom =
      (mapFunctorDiagramIso F W hW).hom ≫
        diagramMap (Functor.whiskerRight α (F.mapComposableArrows 4))
          (fun j => mappedIsComplex F (W.obj j) (hW j))
          (fun j => mappedIsComplex F (V.obj j) (hV j)) := by
  apply NatTrans.ext
  funext j
  exact mapFunctorIso_naturality F (α.app j) (hW j) (hV j)

/-- The coefficient comparison on a cyclic window is the existing cyclic
compression comparison, retaining both canonical outer charts. -/
theorem mapFunctorIso_cyclic_eq {X Y : C} (i : X ⟶ X) (j : X ⟶ Y) (k : Y ⟶ X)
    (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0) :
    mapFunctorIso F (mk₄ i j k i) (cyclicIsComplex i j k hij hjk hki) =
      CyclicCompression.mapFunctorIso F i j k hij hjk hki := rfl

end CategoryTheory.ShortComplex.ExactWindowCompression
