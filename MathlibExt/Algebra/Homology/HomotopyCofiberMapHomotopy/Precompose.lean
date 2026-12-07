/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Constructor
public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.DataNaturality
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Functor

/-!
# Precomposition of cofiber-map homotopies by a strict square

A strict arrow square pulls the target homotopy back along its target
map and the second source data back along its source map. Their source
condition is preserved. The resulting map homotopy is precisely native
precomposition by the actual arbitrary-shape cofiber map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' K : HomologicalComplex C c}
  (φ : F ⟶ G) (ψ : F' ⟶ G') [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
  {f₁ f₂ : homotopyCofiber ψ ⟶ K}
  (H : Homotopy (inr ψ ≫ f₁) (inr ψ ≫ f₂)) (γ : SecondSourceData F' K)
  (a : Arrow.mk φ ⟶ Arrow.mk ψ)

/-- Pull back the target-map homotopy using the actual natural target inclusion. -/
def precomposeTargetHomotopy :
    Homotopy (inr φ ≫ (mapArrowHomAnyShape a ≫ f₁))
      (inr φ ≫ (mapArrowHomAnyShape a ≫ f₂)) :=
  (Homotopy.ofEq (by
    rw [← Category.assoc, inr_mapArrowHomAnyShape, Category.assoc])).trans
      ((H.compLeft a.right).trans (Homotopy.ofEq (by
        symm
        rw [← Category.assoc, inr_mapArrowHomAnyShape, Category.assoc])))

@[simp]
theorem precomposeTargetHomotopy_hom (i j : ι) :
    (precomposeTargetHomotopy φ ψ H a).hom i j = a.right.f i ≫ H.hom i j := by
  simp [precomposeTargetHomotopy, Homotopy.trans, Homotopy.ofEq]

variable (hsource : ∀ i j (hji : c.Rel j i),
  inlX ψ i j hji ≫ f₁.f j = boundary γ i j hji + ψ.f i ≫ H.hom i j +
    inlX ψ i j hji ≫ f₂.f j)

/-- The source condition is pulled back by the actual source component
of the strict square. -/
theorem precompose_source_condition (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (mapArrowHomAnyShape a ≫ f₁).f j =
      boundary (precompose γ a.left) i j hji +
        φ.f i ≫ (precomposeTargetHomotopy φ ψ H a).hom i j +
          inlX φ i j hji ≫ (mapArrowHomAnyShape a ≫ f₂).f j := by
  have hw : a.left.f i ≫ ψ.f i = φ.f i ≫ a.right.f i := by
    simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom a.w i
  have hwH : a.left.f i ≫ ψ.f i ≫ H.hom i j =
      φ.f i ≫ a.right.f i ≫ H.hom i j := by
    simpa only [Category.assoc] using congrArg (fun z => z ≫ H.hom i j) hw
  have hh := congrArg (fun z => a.left.f i ≫ z) (hsource i j hji)
  simpa only [HomologicalComplex.comp_f, inlX_mapArrowHomAnyShape_assoc,
    boundary_precompose, precomposeTargetHomotopy_hom,
    Preadditive.comp_add, Category.assoc, hwH] using hh

/-- The constructed homotopy on the precomposed maps, using both pulled-back components. -/
def descHomotopyPrecompose :
    Homotopy (mapArrowHomAnyShape a ≫ f₁) (mapArrowHomAnyShape a ≫ f₂) :=
  descHomotopyAnyShape φ (precomposeTargetHomotopy φ ψ H a) (precompose γ a.left)
    (precompose_source_condition φ ψ H γ a hsource)

/-- The construction commutes with native precomposition by the strict
arbitrary-shape cofiber map. -/
theorem descHomotopyPrecompose_eq_compLeft :
    descHomotopyPrecompose φ ψ H γ a hsource =
      (descHomotopyAnyShape ψ H γ hsource).compLeft (mapArrowHomAnyShape a) := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X φ (c.next i) i hi
      · simp [descHomotopyPrecompose, Homotopy.compLeft_hom,
          precompose, Category.assoc]
      · simp [descHomotopyPrecompose, Homotopy.compLeft_hom,
          precomposeTargetHomotopy_hom, Category.assoc]
    · apply ext_from_X' φ i hi
      simp [descHomotopyPrecompose, Homotopy.compLeft_hom,
        precomposeTargetHomotopy_hom, Category.assoc]
  · simp only [Homotopy.zero _ _ _ hji]

end HomologicalComplex.homotopyCofiber.MapHomotopy
