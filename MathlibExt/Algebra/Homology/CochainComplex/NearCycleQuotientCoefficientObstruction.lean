/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleQuotientProjectiveReader

/-!
# Coefficients of the adjacent quotient kernel and positive Roos obstruction

Natural transformations of decreasing cochain diagrams preserve the original
adjacent quotient projection. This actual square gives the native map between
its kernel towers. The kernel maps preserve identities and composition, and
their original inclusions retain the same successor near-cycle coefficients.

Sequential limits preserve the quotient square and every compatible homology
reader. With exact countable products, the positive native Roos obstruction is
natural for these coefficients. The coefficient transformations are arbitrary;
their monicity, epimorphy and invertibility are not required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.DecreasingDiagram

universe u v

namespace CochainComplex.DecreasingDiagram.AdjacentQuotient

variable {C : Type u} [Category.{v} C] [Abelian C]
    {F G H : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- The original quotient-projection square gives the native map of kernel towers. -/
abbrev quotientProjectionKernelMap (τ : F ⟶ G) (p n : ℤ) :
    kernel (cokernel.π (towerAdjacentMap F p n)) ⟶
      kernel (cokernel.π (towerAdjacentMap G p n)) :=
  kernel.map (cokernel.π (towerAdjacentMap F p n))
    (cokernel.π (towerAdjacentMap G p n))
    (sequentialSuccessorMap (towerCoefficientMap τ p n)) (quotientCoefficientMap τ p n)
    (π_quotientCoefficientMap τ p n)

/-- Kernel coefficients retain the same original successor near-cycle component. -/
@[reassoc]
theorem quotientProjectionKernelMap_ι (τ : F ⟶ G) (p n : ℤ) :
    quotientProjectionKernelMap τ p n ≫ kernel.ι (cokernel.π (towerAdjacentMap G p n)) =
      kernel.ι (cokernel.π (towerAdjacentMap F p n)) ≫
        sequentialSuccessorMap (towerCoefficientMap τ p n) := by
  simp only [quotientProjectionKernelMap, kernel.map, kernel.lift_ι]

/-- Identity diagram coefficients give the original identity kernel map. -/
@[simp]
theorem quotientProjectionKernelMap_id (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    quotientProjectionKernelMap (𝟙 F) p n = 𝟙 _ := by
  have hs : sequentialSuccessorMap (𝟙 (tower F p n)) = 𝟙 _ := by
    apply NatTrans.ext
    funext i
    rfl
  apply (cancel_mono (kernel.ι (cokernel.π (towerAdjacentMap F p n)))).1
  simp only [quotientProjectionKernelMap_ι, towerCoefficientMap_id, hs,
    Category.comp_id, Category.id_comp]

/-- Kernel coefficients compose with the actual original diagram transformations. -/
theorem quotientProjectionKernelMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (p n : ℤ) :
    quotientProjectionKernelMap (τ ≫ σ) p n =
      quotientProjectionKernelMap τ p n ≫ quotientProjectionKernelMap σ p n := by
  have hs : sequentialSuccessorMap (towerCoefficientMap (τ ≫ σ) p n) =
      sequentialSuccessorMap (towerCoefficientMap τ p n) ≫
        sequentialSuccessorMap (towerCoefficientMap σ p n) := by
    simpa only [towerCoefficientMap_comp] using
      (show sequentialSuccessorMap (towerCoefficientMap τ p n ≫ towerCoefficientMap σ p n) =
          sequentialSuccessorMap (towerCoefficientMap τ p n) ≫
            sequentialSuccessorMap (towerCoefficientMap σ p n) from by
        apply NatTrans.ext
        funext i
        rfl)
  apply (cancel_mono (kernel.ι (cokernel.π (towerAdjacentMap H p n)))).1
  simp only [Category.assoc, quotientProjectionKernelMap_ι_assoc,
    quotientProjectionKernelMap_ι, hs]

section SequentialLimits

variable [HasLimitsOfShape ℕᵒᵖ C]

/-- The native limit functor preserves the actual quotient-projection coefficient square. -/
@[reassoc]
theorem limMap_quotientCoefficientMap_projection (τ : F ⟶ G) (p n : ℤ) :
    limMap (cokernel.π (towerAdjacentMap F p n)) ≫ limMap (quotientCoefficientMap τ p n) =
      limMap (sequentialSuccessorMap (towerCoefficientMap τ p n)) ≫
        limMap (cokernel.π (towerAdjacentMap G p n)) := by
  simpa only [limMap_eq, Functor.map_comp] using
    congrArg (fun f : sequentialSuccessorTower (tower F p n) ⟶
      cokernel (towerAdjacentMap G p n) => limMap f) (π_quotientCoefficientMap τ p n)

/-- Compatible quotient homology readers remain natural after taking sequential limits. -/
@[reassoc]
theorem limMap_homologyReader_coefficient (τ : F ⟶ G) (p n : ℤ) :
    limMap (quotientCoefficientMap τ p n) ≫ limMap (homologyReader G p n) =
      limMap (homologyReader F p n) ≫
        limMap ((Functor.const ℕᵒᵖ).map
          (HomologicalComplex.homologyMap (quotientComplexMap τ p 1) n)) := by
  simpa only [limMap_eq, Functor.map_comp] using
    congrArg (fun f : cokernel (towerAdjacentMap F p n) ⟶
      (Functor.const ℕᵒᵖ).obj (QuotientModel.complex G p 1).homology n => limMap f)
      (homologyReader_coefficient τ p n)

/-- An actual compatible lift transports along arbitrary coefficients, without
projectivity or an assumed obstruction equation. -/
theorem compatible_lift_coefficient (τ : F ⟶ G) (p n : ℤ) {P : C}
    (x : P ⟶ limit (cokernel (towerAdjacentMap F p n)))
    (y : P ⟶ limit (sequentialSuccessorTower (tower F p n)))
    (hy : y ≫ limMap (cokernel.π (towerAdjacentMap F p n)) = x) :
    (y ≫ limMap (sequentialSuccessorMap (towerCoefficientMap τ p n))) ≫
        limMap (cokernel.π (towerAdjacentMap G p n)) =
      x ≫ limMap (quotientCoefficientMap τ p n) := by
  rw [Category.assoc, ← limMap_quotientCoefficientMap_projection, ← Category.assoc, hy]

end SequentialLimits

section PositiveRoosObstruction

variable [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C]

/-- The positive native quotient-limit obstruction preserves arbitrary diagram coefficients. -/
@[reassoc]
theorem quotient_positiveObstruction_coefficient (τ : F ⟶ G) (p n : ℤ) :
    sequentialEpiObstruction (cokernel.π (towerAdjacentMap F p n)) ≫
        sequentialLimOneMap (quotientProjectionKernelMap τ p n) =
      limMap (quotientCoefficientMap τ p n) ≫
        sequentialEpiObstruction (cokernel.π (towerAdjacentMap G p n)) :=
  sequentialEpiObstruction_naturality
    (g := cokernel.π (towerAdjacentMap F p n))
    (g' := cokernel.π (towerAdjacentMap G p n))
    (sequentialSuccessorMap (towerCoefficientMap τ p n)) (quotientCoefficientMap τ p n)
    (π_quotientCoefficientMap τ p n)

/-- The same positive obstruction equation is retained for every compatible quotient point. -/
theorem quotient_positiveObstruction_point_coefficient (τ : F ⟶ G) (p n : ℤ) {P : C}
    (x : P ⟶ limit (cokernel (towerAdjacentMap F p n))) :
    (x ≫ limMap (quotientCoefficientMap τ p n)) ≫
        sequentialEpiObstruction (cokernel.π (towerAdjacentMap G p n)) =
      (x ≫ sequentialEpiObstruction (cokernel.π (towerAdjacentMap F p n))) ≫
        sequentialLimOneMap (quotientProjectionKernelMap τ p n) := by
  rw [Category.assoc, ← quotient_positiveObstruction_coefficient, ← Category.assoc]

end PositiveRoosObstruction

end CochainComplex.DecreasingDiagram.AdjacentQuotient
