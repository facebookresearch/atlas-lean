/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Constructor
public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.DataNaturality

/-!
# Following a cofiber-map homotopy by a chain map

Postcomposition follows both the supplied target homotopy and every
second source component by the same chain map. The signed source
condition is preserved, and the constructed homotopy is exactly the
native postcomposition of the original homotopy.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G K K' : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ]
  {f₁ f₂ : homotopyCofiber φ ⟶ K}
  (H : Homotopy (inr φ ≫ f₁) (inr φ ≫ f₂)) (γ : SecondSourceData F K)
  (k : K ⟶ K')

/-- The supplied target-map homotopy followed by the actual chain map. -/
def postcomposeTargetHomotopy :
    Homotopy (inr φ ≫ (f₁ ≫ k)) (inr φ ≫ (f₂ ≫ k)) :=
  (Homotopy.ofEq (Category.assoc (inr φ) f₁ k).symm).trans
    ((H.compRight k).trans (Homotopy.ofEq (Category.assoc (inr φ) f₂ k)))

@[simp]
theorem postcomposeTargetHomotopy_hom (i j : ι) :
    (postcomposeTargetHomotopy φ H k).hom i j = H.hom i j ≫ k.f j := by
  simp [postcomposeTargetHomotopy, Homotopy.trans, Homotopy.ofEq]

variable (hsource : ∀ i j (hji : c.Rel j i),
  inlX φ i j hji ≫ f₁.f j = boundary γ i j hji + φ.f i ≫ H.hom i j +
    inlX φ i j hji ≫ f₂.f j)

/-- The source condition is preserved by postcomposition of its actual data. -/
theorem postcompose_source_condition (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (f₁ ≫ k).f j =
      boundary (postcompose γ k) i j hji +
        φ.f i ≫ (postcomposeTargetHomotopy φ H k).hom i j +
          inlX φ i j hji ≫ (f₂ ≫ k).f j := by
  have hh := congrArg (fun z => z ≫ k.f j) (hsource i j hji)
  simpa only [HomologicalComplex.comp_f, boundary_postcompose,
    postcomposeTargetHomotopy_hom, Preadditive.add_comp, Category.assoc] using hh

/-- The constructed postcomposed homotopy uses the postcomposed target
homotopy and second source data. -/
def descHomotopyPostcompose : Homotopy (f₁ ≫ k) (f₂ ≫ k) :=
  descHomotopyAnyShape φ (postcomposeTargetHomotopy φ H k) (postcompose γ k)
    (postcompose_source_condition φ H γ k hsource)

/-- Construction of the cofiber-map homotopy commutes with native
postcomposition, for every complex shape. -/
theorem descHomotopyPostcompose_eq_compRight :
    descHomotopyPostcompose φ H γ k hsource =
      (descHomotopyAnyShape φ H γ hsource).compRight k := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ (c.next i) i hi
      · simp [descHomotopyPostcompose, Homotopy.compRight_hom,
          postcompose, Category.assoc]
      · simp [descHomotopyPostcompose, Homotopy.compRight_hom,
          postcomposeTargetHomotopy_hom, Category.assoc]
    · apply ext_from_X' φ i hi
      simp [descHomotopyPostcompose, Homotopy.compRight_hom,
        postcomposeTargetHomotopy_hom, Category.assoc]
  · simp only [Homotopy.zero _ _ _ hji]

end HomologicalComplex.homotopyCofiber.MapHomotopy
