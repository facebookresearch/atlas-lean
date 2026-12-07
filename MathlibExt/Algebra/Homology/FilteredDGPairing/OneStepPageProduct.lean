/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FilteredDGPairing.OneStepPageNaturality
public import MathlibExt.Algebra.Homology.FilteredDGPairing.PageEndpointProduct
public import MathlibExt.Algebra.Homology.FilteredDGPairing.SinglePairing

/-!
# Original DG products in one-step native page charts

The one-step native page charts identify the finite-page product with
the original DG cohomology product. The proof uses the literal finite
cohomology-to-page representative, the actual finite DG product square
and its inclusion into total cohomology.

For native single complexes, the resulting page product reads out the
original tensor morphism. This is a computation of the constructed
native page multiplication, with no input multiplication on a page.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.OneStep

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {K L M : CochainComplex C ℤ} (P : Degreewise K L M) (w w' : ℤ)
  [HomologicalComplex.HasTensor K L]
  [∀ a b : ℤ, HomologicalComplex.HasTensor
    ((diagram K w).obj (a : EInt)) ((diagram L w').obj (b : EInt))]

/-- In actual one-step page charts, the native page product is the original DG cohomology product. -/
@[reassoc]
theorem pageProduct_cohomology (r : ℤ) (hr : 1 ≤ r) (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2) (hk : k = t.1 + t.2)
    (hw : w = -pq.1) (hw' : w' = -pq'.1) (hs : w + w' = -t.1) (hnm : n + m = k) :
    ((pageIso K w r hr pq n hn hw).inv ⊗ₘ (pageIso L w' r hr pq' m hm hw').inv) ≫
        ((ofPairing P w w').intervalPairing (map_mono K w) (map_mono L w')
          (map_mono M (w + w'))).pagePairTo r hr pq pq' t ht ≫
        (pageIso M (w + w') r hr t k hk hs).hom = P.homologyProductAt n m k hnm := by
  rw [pageIso_inv K w r hr pq n hn hw, pageIso_inv L w' r hr pq' m hm hw']
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [(ofPairing P w w').nativePage_finiteProduct_assoc (map_mono K w) (map_mono L w')
    (map_mono M (w + w')) r hr pq pq' t ht n m k w w' hn hm hk hw hw' hs hnm,
    cohomologyToPageAt_pageIso, cohomologyWeightIso_hom,
    ← (ofPairing P w w').finite_total_cohomology_product (map_mono M (w + w'))
      w w' n m k hnm,
    ← cohomologyWeightIso_hom K w n, ← cohomologyWeightIso_hom L w' m,
    tensorHom_comp_tensorHom_assoc]
  simp only [Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp]

end HomologicalComplex.DGCochainPairing.OneStep

namespace HomologicalComplex.DGCochainPairing

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  (A B T : C) (n m : ℤ) (p : A ⊗ B ⟶ T) (w w' : ℤ)
  [HomologicalComplex.HasTensor
    ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A)
    ((HomologicalComplex.single C (ComplexShape.up ℤ) m).obj B)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor
    ((OneStep.diagram ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A) w).obj (a : EInt))
    ((OneStep.diagram ((HomologicalComplex.single C (ComplexShape.up ℤ) m).obj B) w').obj (b : EInt))]

/-- The native one-step single-complex page product computes the original tensor morphism. -/
@[reassoc]
theorem singlePairing_pageProduct (r : ℤ) (hr : 1 ≤ r) (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2) (hk : n + m = t.1 + t.2)
    (hw : w = -pq.1) (hw' : w' = -pq'.1) (hs : w + w' = -t.1) :
    let K := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A
    let L := (HomologicalComplex.single C (ComplexShape.up ℤ) m).obj B
    let M := (HomologicalComplex.single C (ComplexShape.up ℤ) (n + m)).obj T
    let P := singlePairing A B T n m p
    let x := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n A).inv ≫
      (OneStep.pageIso K w r hr pq n hn hw).inv
    let y := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) m B).inv ≫
      (OneStep.pageIso L w' r hr pq' m hm hw').inv
    let z := (OneStep.pageIso M (w + w') r hr t (n + m) hk hs).hom ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (n + m) T).hom
    (x ⊗ₘ y) ≫ ((OneStep.ofPairing P w w').intervalPairing (OneStep.map_mono K w)
      (OneStep.map_mono L w') (OneStep.map_mono M (w + w'))).pagePairTo r hr pq pq' t ht ≫ z = p := by
  dsimp only
  rw [← tensorHom_comp_tensorHom_assoc, Category.assoc,
    OneStep.pageProduct_cohomology_assoc, singlePairing_cohomology]

end HomologicalComplex.DGCochainPairing
