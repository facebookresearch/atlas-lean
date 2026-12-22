/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import Mathlib.CategoryTheory.Whiskering
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopyCofiber

/-!
# Naturality of integer-chain cofiber homology comparisons

Zero extension from natural chain degrees to integer chain degrees commutes
with homotopy-cofiber homology. The comparison combines the cofiber extension
isomorphism with the homology extension isomorphism. Its naturality applies to
an actual square of chain maps and preserves the down-to-down degree convention.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex.homotopyCofiber

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] [CategoryWithHomology C]

private theorem hNat : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j :=
  fun j ↦ ⟨j + 1, by simp⟩

private theorem hInt : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j :=
  fun j ↦ ⟨j + 1, by simp⟩

private abbrev e := ComplexShape.embeddingDownNatToInt

/-- The cofiber-homology comparison for zero extension, natural in the arrow. -/
noncomputable def integerHomologyComparison (n : ℕ) :
    (((e).extendFunctor C).mapArrow ⋙ homotopyCofiberFunctor hInt) ⋙
        homologyFunctor C (ComplexShape.down ℤ) (n : ℤ) ≅
      homotopyCofiberFunctor hNat ⋙ homologyFunctor C (ComplexShape.down ℕ) n :=
  isoWhiskerRight (extendNatIso e hNat hInt)
      (homologyFunctor C (ComplexShape.down ℤ) (n : ℤ)) ≪≫
    Functor.associator (homotopyCofiberFunctor hNat) ((e).extendFunctor C)
      (homologyFunctor C (ComplexShape.down ℤ) (n : ℤ)) ≪≫
    isoWhiskerLeft (homotopyCofiberFunctor hNat)
      (homologyFunctorExtendDownNatToIntIso (C := C) n)

/-- The component is the actual cofiber map followed by the degree comparison. -/
@[simp]
theorem integerHomologyComparison_hom_app (n : ℕ)
    (φ : Arrow (ChainComplex C ℕ)) :
    (integerHomologyComparison C n).hom.app φ =
      homologyMap (extendIso φ.hom e).hom (n : ℤ) ≫
        ((homotopyCofiber φ.hom).extendHomologyIso e rfl).hom := by
  simp [integerHomologyComparison, extendNatIso,
    homologyFunctorExtendDownNatToIntIso]

/-- A square of chain maps commutes with the integer-chain homology comparison. -/
@[reassoc]
theorem integerHomologyComparison_naturality (n : ℕ)
    {φ ψ : Arrow (ChainComplex C ℕ)} (a : φ ⟶ ψ) :
    homologyMap
        (mapArrowHom (extendMap φ.hom e) (extendMap ψ.hom e) hInt
          (((e).extendFunctor C).mapArrow.map a)) (n : ℤ) ≫
        (integerHomologyComparison C n).hom.app ψ =
      (integerHomologyComparison C n).hom.app φ ≫
        homologyMap (mapArrowHom φ.hom ψ.hom hNat a) n := by
  simpa only [Functor.comp_map, homotopyCofiberFunctor_map, homologyFunctor_map]
    using (integerHomologyComparison C n).hom.naturality a

/-- The inverse comparison is natural in the same square. -/
@[reassoc]
theorem integerHomologyComparison_inv_naturality (n : ℕ)
    {φ ψ : Arrow (ChainComplex C ℕ)} (a : φ ⟶ ψ) :
    homologyMap (mapArrowHom φ.hom ψ.hom hNat a) n ≫
        (integerHomologyComparison C n).inv.app ψ =
      (integerHomologyComparison C n).inv.app φ ≫
        homologyMap
          (mapArrowHom (extendMap φ.hom e) (extendMap ψ.hom e) hInt
            (((e).extendFunctor C).mapArrow.map a)) (n : ℤ) := by
  simpa only [Functor.comp_map, homotopyCofiberFunctor_map, homologyFunctor_map]
    using (integerHomologyComparison C n).inv.naturality a

end HomologicalComplex.homotopyCofiber
