/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.SquareWitness
public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Algebra

/-!
# Composition and reversal of second square witnesses

Adding second source witnesses composes the induced homotopies of
cofiber maps. Negating a second witness reverses its map homotopy.
The identities recover the actual homotopy components on every shape.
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
  (H₁ H₂ H₃ : Homotopy (φ ≫ b) (a ≫ ψ))
  (Z₁ Z₂ : SecondSourceData F G')
  (h₁ : ∀ i j (hji : c.Rel j i), H₁.hom i j = boundary Z₁ i j hji + H₂.hom i j)
  (h₂ : ∀ i j (hji : c.Rel j i), H₂.hom i j = boundary Z₂ i j hji + H₃.hom i j)

theorem trans_square_condition (i j : ι) (hji : c.Rel j i) :
    H₁.hom i j = boundary (Z₁ + Z₂) i j hji + H₃.hom i j := by
  rw [h₁ i j hji, h₂ i j hji, boundary_add]
  abel

/-- Addition of second square witnesses composes the actual induced map homotopies. -/
theorem homotopyOfSquareWitnessChange_add_eq_trans :
    homotopyOfSquareWitnessChange H₁ H₃ (Z₁ + Z₂)
      (trans_square_condition H₁ H₂ H₃ Z₁ Z₂ h₁ h₂) =
        (homotopyOfSquareWitnessChange H₁ H₂ Z₁ h₁).trans
          (homotopyOfSquareWitnessChange H₂ H₃ Z₂ h₂) := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ (c.next i) i hi
      · simp [Homotopy.trans_hom, Preadditive.comp_add, Preadditive.add_comp]
      · simp [Homotopy.trans_hom, Preadditive.comp_add]
    · apply ext_from_X' φ i hi
      simp [Homotopy.trans_hom, Preadditive.comp_add]
  · simp only [Homotopy.zero _ _ _ hji]

section Reversal

variable (H H' : Homotopy (φ ≫ b) (a ≫ ψ)) (Z : SecondSourceData F G')
  (hZ : ∀ i j (hji : c.Rel j i), H.hom i j = boundary Z i j hji + H'.hom i j)

theorem symm_square_condition (i j : ι) (hji : c.Rel j i) :
    H'.hom i j = boundary (-Z) i j hji + H.hom i j := by
  rw [boundary_neg, hZ i j hji]
  abel

/-- Negating the second witness reverses the actual map homotopy. -/
theorem homotopyOfSquareWitnessChange_neg_eq_symm :
    homotopyOfSquareWitnessChange H' H (-Z) (symm_square_condition H H' Z hZ) =
      (homotopyOfSquareWitnessChange H H' Z hZ).symm := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ (c.next i) i hi
      · simp [Homotopy.symm_hom, Preadditive.comp_neg, Preadditive.neg_comp]
      · simp [Homotopy.symm_hom, Preadditive.comp_neg]
    · apply ext_from_X' φ i hi
      simp [Homotopy.symm_hom, Preadditive.comp_neg]
  · simp only [Homotopy.zero _ _ _ hji]

end Reversal

end HomologicalComplex.homotopyCofiber.MapHomotopy
