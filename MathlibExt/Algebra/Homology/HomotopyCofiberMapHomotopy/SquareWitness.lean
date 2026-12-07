/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Constructor
public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.DataNaturality
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.HomotopySquare

/-!
# Changing the specified square homotopy

Two square homotopies on the same source and target maps induce homotopic
cofiber maps when their difference is the signed boundary of specified
related two-step data. The target part of this map homotopy is zero and
the source part is the second witness followed by the native target
inclusion. This statement is valid for every complex shape.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
  {a : F ⟶ F'} {b : G ⟶ G'}
  (H₁ H₂ : Homotopy (φ ≫ b) (a ≫ ψ))
  (Z : SecondSourceData F G')
  (hZ : ∀ i j (hji : c.Rel j i), H₁.hom i j = boundary Z i j hji + H₂.hom i j)

/-- A genuine map homotopy from a supplied second witness for the change
of square homotopy, without a predecessor or boundary-vanishing assumption. -/
def homotopyOfSquareWitnessChange :
    Homotopy (mapOfHomotopyAnyShape H₁) (mapOfHomotopyAnyShape H₂) :=
  descHomotopyAnyShape φ (Homotopy.ofEq (by simp)) (postcompose Z (inr ψ)) (by
    intro i j hji
    simp only [inlX_mapOfHomotopyAnyShape_f,
      boundary_postcompose, Homotopy.ofEq_hom, Pi.zero_apply,
      comp_zero, add_zero, inr_f]
    rw [hZ i j hji]
    simp only [Preadditive.add_comp]
    abel)

/-- Changing only the square witness gives a map homotopy with zero
target component. -/
@[reassoc (attr := simp)]
theorem inrX_homotopyOfSquareWitnessChange_hom (i j : ι) :
    inrX φ i ≫ (homotopyOfSquareWitnessChange H₁ H₂ Z hZ).hom i j = 0 := by
  simp [homotopyOfSquareWitnessChange]

/-- The source component is exactly the supplied second witness through
the native cofiber inclusion of the target complex. -/
@[reassoc (attr := simp)]
theorem inlX_homotopyOfSquareWitnessChange_hom (k i j : ι)
    (hik : c.Rel i k) (hji : c.Rel j i) :
    inlX φ k i hik ≫ (homotopyOfSquareWitnessChange H₁ H₂ Z hZ).hom i j =
      Z k j ⟨i, hji, hik⟩ ≫ inrX ψ j := by
  simp [homotopyOfSquareWitnessChange, postcompose]

variable [CategoryWithHomology C]

/-- The second-witness relation identifies the actual homology maps. -/
theorem homologyMap_of_squareWitnessChange (i : ι) :
    HomologicalComplex.homologyMap (mapOfHomotopyAnyShape H₁) i =
      HomologicalComplex.homologyMap (mapOfHomotopyAnyShape H₂) i :=
  (homotopyOfSquareWitnessChange H₁ H₂ Z hZ).homologyMap_eq i

/-- These two actual cofiber maps are quasi-isomorphisms simultaneously. -/
theorem quasiIso_iff_of_squareWitnessChange :
    QuasiIso (mapOfHomotopyAnyShape H₁) ↔ QuasiIso (mapOfHomotopyAnyShape H₂) :=
  (homotopyOfSquareWitnessChange H₁ H₂ Z hZ).quasiIso_iff

end HomologicalComplex.homotopyCofiber.MapHomotopy
