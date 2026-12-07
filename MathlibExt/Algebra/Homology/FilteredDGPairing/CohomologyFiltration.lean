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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Cohomology
public import MathlibExt.Algebra.Homology.FilteredDGPairing.Filtered
public import MathlibExt.Algebra.Homology.FilteredDGPairing.ImageProduct

/-!
# Multiplication on the total cohomology filtration

The piece at cut `a` is the canonical image of
`Hⁿ(F_a) ⟶ Hⁿ(F_top)`. A filtered DG pairing gives a finite-cut
cochain lift at `a,b`. Its inclusion equation makes that finite DG
pairing compatible with the original total pairing. The resulting
cohomology square constructs a product on the image pieces at `a,b`
into the piece at `a+b`.

The filtration product is therefore an equation of the supplied DG
maps and their cohomology projections. No product on image objects or
on an abutment is given as an assumption.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.FilteredDGImages

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- The actual cohomology inclusion from one filtered piece to the total complex. -/
abbrev cohomologyToTotal (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) :
    (J.obj (a : EInt)).homology n ⟶ (J.obj ⊤).homology n :=
  HomologicalComplex.homologyMap
    (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))) n

/-- The finite-cut DG product, obtained by restricting the constructed native cochain lift. -/
def finiteDGPairing
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f)) (a b : ℤ) :
    Degreewise (F.obj (a : EInt)) (G.obj (b : EInt)) (H.obj ((a + b : ℤ) : EInt)) :=
  HomologicalComplex.DGCochainPairing.ofTensorMap (D.finitePair hH a b)

/-- The finite DG pairing is compatible with the original total components.
This is detected on the actual tensor coproduct summands of the inclusion equation. -/
theorem finiteDGPairing_compatible
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f)) (a b : ℤ) :
    (D.finiteDGPairing hH a b).Compatible D.total
      (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)))
      (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) := by
  apply Degreewise.compatible_of_tensorMap
  rw [finiteDGPairing, HomologicalComplex.DGCochainPairing.toTensorMap_ofTensorMap]
  exact (D.finitePair_inclusion hH a b).symm

/-- The literal finite/total cohomology product square is a consequence of the DG inclusion. -/
@[reassoc]
theorem finite_total_cohomology_product
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b n m k : ℤ) (hnm : n + m = k) :
    (cohomologyToTotal F n a ⊗ₘ cohomologyToTotal G m b) ≫
        D.total.homologyProductAt n m k hnm =
      (D.finiteDGPairing hH a b).homologyProductAt n m k hnm ≫
        cohomologyToTotal H k (a + b) :=
  (D.finiteDGPairing_compatible hH a b).homologyProductAt n m k hnm

/-- The canonical image piece of total cohomology at one filtration cut. -/
abbrev cohomologyImage (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) : C :=
  Abelian.image (cohomologyToTotal J n a)

/-- Product on the actual cohomology image pieces, constructed from the finite DG lift. -/
def cohomologyImageProduct
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b n m k : ℤ) (hnm : n + m = k) :
    cohomologyImage F n a ⊗ cohomologyImage G m b ⟶ cohomologyImage H k (a + b) :=
  imageProduct (cohomologyToTotal F n a) (cohomologyToTotal G m b)
    (cohomologyToTotal H k (a + b)) (D.total.homologyProductAt n m k hnm)
    ((D.finiteDGPairing hH a b).homologyProductAt n m k hnm)
    (D.finite_total_cohomology_product hH a b n m k hnm)

/-- Inclusion of the filtration product gives the original product on total cohomology. -/
@[reassoc]
theorem cohomologyImageProduct_inclusion
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b n m k : ℤ) (hnm : n + m = k) :
    D.cohomologyImageProduct hH a b n m k hnm ≫
        Abelian.image.ι (cohomologyToTotal H k (a + b)) =
      (Abelian.image.ι (cohomologyToTotal F n a) ⊗ₘ
        Abelian.image.ι (cohomologyToTotal G m b)) ≫ D.total.homologyProductAt n m k hnm :=
  imageProduct_inclusion _ _ _ _ _ _

/-- Finite cocycle classes give the exact image-filtration product under its original projections. -/
@[reassoc]
theorem cohomologyImageProduct_representatives
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b n m k : ℤ) (hnm : n + m = k) :
    (Abelian.factorThruImage (cohomologyToTotal F n a) ⊗ₘ
      Abelian.factorThruImage (cohomologyToTotal G m b)) ≫
        D.cohomologyImageProduct hH a b n m k hnm =
      (D.finiteDGPairing hH a b).homologyProductAt n m k hnm ≫
        Abelian.factorThruImage (cohomologyToTotal H k (a + b)) :=
  imageProduct_representatives _ _ _ _ _ _

end HomologicalComplex.DGCochainPairing.Filtered
