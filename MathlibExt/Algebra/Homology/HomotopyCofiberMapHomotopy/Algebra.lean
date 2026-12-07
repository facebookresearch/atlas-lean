/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Constructor

/-!
# Composition and reversal of cofiber-map homotopies

The signed second source boundary is additive. Adding the second source
data and composing the target homotopies composes the constructed map
homotopies. Negating that data and reversing the target homotopy reverses
the constructed map homotopy. These identities hold on the actual
homotopy components for any complex shape.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G K : HomologicalComplex C c}

theorem boundary_add (γ₁ γ₂ : SecondSourceData F K) (i j : ι) (hji : c.Rel j i) :
    boundary (γ₁ + γ₂) i j hji = boundary γ₁ i j hji + boundary γ₂ i j hji := by
  by_cases hp : c.Rel (c.prev j) j <;> by_cases hn : c.Rel i (c.next i)
  all_goals simp [boundary, incoming, outgoing, hp, hn,
    Preadditive.add_comp, Preadditive.comp_add, sub_add_sub_comm]

theorem boundary_neg (γ : SecondSourceData F K) (i j : ι) (hji : c.Rel j i) :
    boundary (-γ) i j hji = -boundary γ i j hji := by
  by_cases hp : c.Rel (c.prev j) j <;> by_cases hn : c.Rel i (c.next i)
  all_goals simp [boundary, incoming, outgoing, hp, hn,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_sub]

variable (φ : F ⟶ G) [HasHomotopyCofiber φ]
  {f₁ f₂ f₃ : homotopyCofiber φ ⟶ K}
  (H₁ : Homotopy (inr φ ≫ f₁) (inr φ ≫ f₂))
  (H₂ : Homotopy (inr φ ≫ f₂) (inr φ ≫ f₃))
  (γ₁ γ₂ : SecondSourceData F K)
  (h₁ : ∀ i j (hji : c.Rel j i),
    inlX φ i j hji ≫ f₁.f j = boundary γ₁ i j hji + φ.f i ≫ H₁.hom i j +
      inlX φ i j hji ≫ f₂.f j)
  (h₂ : ∀ i j (hji : c.Rel j i),
    inlX φ i j hji ≫ f₂.f j = boundary γ₂ i j hji + φ.f i ≫ H₂.hom i j +
      inlX φ i j hji ≫ f₃.f j)

/-- Source compatibility for composition of the actual target homotopies and second data. -/
theorem trans_source_condition (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ f₁.f j = boundary (γ₁ + γ₂) i j hji +
      φ.f i ≫ (H₁.trans H₂).hom i j + inlX φ i j hji ≫ f₃.f j := by
  rw [h₁ i j hji, h₂ i j hji, boundary_add]
  simp only [Homotopy.trans_hom, Pi.add_apply, Preadditive.comp_add]
  abel

/-- Construct the composite cofiber-map homotopy from the composed target homotopy. -/
def descHomotopyTrans : Homotopy f₁ f₃ :=
  descHomotopyAnyShape φ (H₁.trans H₂) (γ₁ + γ₂)
    (trans_source_condition φ H₁ H₂ γ₁ γ₂ h₁ h₂)

/-- The construction preserves native composition of homotopies. -/
theorem descHomotopyTrans_eq_trans :
    descHomotopyTrans φ H₁ H₂ γ₁ γ₂ h₁ h₂ =
      (descHomotopyAnyShape φ H₁ γ₁ h₁).trans (descHomotopyAnyShape φ H₂ γ₂ h₂) := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ (c.next i) i hi
      · simp [descHomotopyTrans, Homotopy.trans_hom, Preadditive.comp_add]
      · simp [descHomotopyTrans, Homotopy.trans_hom, Preadditive.comp_add]
    · apply ext_from_X' φ i hi
      simp [descHomotopyTrans, Homotopy.trans_hom, Preadditive.comp_add]
  · simp only [Homotopy.zero _ _ _ hji]

section Reversal

variable (H : Homotopy (inr φ ≫ f₁) (inr φ ≫ f₂)) (γ : SecondSourceData F K)
  (hs : ∀ i j (hji : c.Rel j i),
    inlX φ i j hji ≫ f₁.f j = boundary γ i j hji + φ.f i ≫ H.hom i j +
      inlX φ i j hji ≫ f₂.f j)

/-- The signed source condition reverses with the actual target homotopy. -/
theorem symm_source_condition (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ f₂.f j = boundary (-γ) i j hji +
      φ.f i ≫ H.symm.hom i j + inlX φ i j hji ≫ f₁.f j := by
  rw [boundary_neg, hs i j hji]
  simp only [Homotopy.symm_hom, Pi.neg_apply, Preadditive.comp_neg]
  abel

/-- Construct the reversed map homotopy from reversed target and source data. -/
def descHomotopySymm : Homotopy f₂ f₁ :=
  descHomotopyAnyShape φ H.symm (-γ) (symm_source_condition φ H γ hs)

/-- The construction preserves native reversal of homotopies. -/
theorem descHomotopySymm_eq_symm :
    descHomotopySymm φ H γ hs = (descHomotopyAnyShape φ H γ hs).symm := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ (c.next i) i hi
      · simp [descHomotopySymm, Homotopy.symm_hom, Preadditive.comp_neg]
      · simp [descHomotopySymm, Homotopy.symm_hom, Preadditive.comp_neg]
    · apply ext_from_X' φ i hi
      simp [descHomotopySymm, Homotopy.symm_hom, Preadditive.comp_neg]
  · simp only [Homotopy.zero _ _ _ hji]

end Reversal

end HomologicalComplex.homotopyCofiber.MapHomotopy
