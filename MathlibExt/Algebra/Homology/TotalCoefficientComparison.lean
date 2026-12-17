/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The canonical additive coefficient comparison for actual totals

For a bicomplex $M$ and additive $F:C\to D$, the canonical coproduct
comparisons on the original total fibers assemble to
$\operatorname{Tot}(FM)\to F\operatorname{Tot}(M)$. They retain every
original total injection and both original differential signs.

When $F$ preserves the actual fiber coproducts, this comparison is an
isomorphism of complexes. Additivity earns that preservation for finite
fibers; finite-support arguments may earn it for other original fibers.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical

universe u v uD vD w₁ w₂ w₃

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₃ : ComplexShape I₃)
variable [TotalComplexShape c₁ c₂ c₃]

/-- **The original coefficient bicomplex.** Apply $F$ to the two
homological-complex structures with their original shapes.

Source: derived here.
-/
def mapCoefficientBicomplex (M : HomologicalComplex₂ C c₁ c₂) :
    HomologicalComplex₂ D c₁ c₂ :=
  ((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj M

variable (M : HomologicalComplex₂ C c₁ c₂)
variable [M.HasTotal c₃] [(mapCoefficientBicomplex F M).HasTotal c₃]

local notation "fiber" n => M.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c₃) n

/-- **The canonical original total-fiber component.** Its morphism is
exactly the coproduct comparison for $F$ on the original total fiber.

Source: derived here.
-/
def totalCoefficientComponent (n : I₃) :
    ((mapCoefficientBicomplex F M).total c₃).X n ⟶ F.obj ((M.total c₃).X n) :=
  sigmaComparison F (fiber n)

/-- **Original total injections through the coefficient component.**
The image of the original injection is retained at the same pair of indices.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_injection (i : I₁) (j : I₂) (n : I₃)
    (h : ComplexShape.π c₁ c₂ c₃ (i, j) = n) :
    (mapCoefficientBicomplex F M).ιTotal c₃ i j n h ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.ιTotal c₃ i j n h) := ι_comp_sigmaComparison F _ ⟨(i, j), h⟩

/-- **Original zero injections through the coefficient component.**
The same characteristic holds when the pair is outside the specified fiber.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_injectionOrZero (i : I₁) (j : I₂) (n : I₃) :
    (mapCoefficientBicomplex F M).ιTotalOrZero c₃ i j n ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.ιTotalOrZero c₃ i j n) := by
  by_cases h : ComplexShape.π c₁ c₂ c₃ (i, j) = n
  · rw [ιTotalOrZero_eq _ _ _ _ _ h, ιTotalOrZero_eq _ _ _ _ _ h]
    exact totalCoefficientComponent_injection F c₃ M i j n h
  · rw [ιTotalOrZero_eq_zero _ _ _ _ _ h, ιTotalOrZero_eq_zero _ _ _ _ _ h,
      CategoryTheory.Limits.zero_comp, F.map_zero]

/-- **The original horizontal sign is retained.** Additivity carries
its integer unit action through the original horizontal total summand.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_d₁ (i : I₁) (j : I₂) (n : I₃) :
    (mapCoefficientBicomplex F M).d₁ c₃ i j n ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.d₁ c₃ i j n) := by
  change (ComplexShape.ε₁ c₁ c₂ c₃ (i, j) •
    (F.map ((M.d i (c₁.next i)).f j) ≫
      (mapCoefficientBicomplex F M).ιTotalOrZero c₃ (c₁.next i) j n)) ≫ _ = _
  simp only [d₁, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    totalCoefficientComponent_injectionOrZero, Functor.map_zsmul, F.map_comp]

/-- **The original vertical sign is retained.** Additivity carries
its integer unit action through the original vertical total summand.

Source: derived here.
-/
@[reassoc]
lemma totalCoefficientComponent_d₂ (i : I₁) (j : I₂) (n : I₃) :
    (mapCoefficientBicomplex F M).d₂ c₃ i j n ≫ totalCoefficientComponent F c₃ M n =
      F.map (M.d₂ c₃ i j n) := by
  change (ComplexShape.ε₂ c₁ c₂ c₃ (i, j) •
    (F.map ((M.X i).d j (c₂.next j)) ≫
      (mapCoefficientBicomplex F M).ιTotalOrZero c₃ i (c₂.next j) n)) ≫ _ = _
  simp only [d₂, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    totalCoefficientComponent_injectionOrZero, Functor.map_zsmul, F.map_comp]

/-- **The original total coefficient comparison as a complex map.**
The canonical diagonal comparisons commute with the sum of the two
original signed differentials.

Source: derived here.
-/
def totalCoefficientComparison :
    (mapCoefficientBicomplex F M).total c₃ ⟶ (F.mapHomologicalComplex c₃).obj (M.total c₃) where
  f n := totalCoefficientComponent F c₃ M n
  comm' n m _ := by
    apply total.hom_ext
    intro i j h
    calc
      (mapCoefficientBicomplex F M).ιTotal c₃ i j n h ≫
          (totalCoefficientComponent F c₃ M n ≫ F.map ((M.total c₃).d n m)) =
        ((mapCoefficientBicomplex F M).ιTotal c₃ i j n h ≫
          totalCoefficientComponent F c₃ M n) ≫ F.map ((M.total c₃).d n m) :=
            (Category.assoc _ _ _).symm
      _ = F.map (M.ιTotal c₃ i j n h ≫ (M.total c₃).d n m) := by
        rw [totalCoefficientComponent_injection, F.map_comp]
      _ = F.map (M.d₁ c₃ i j m + M.d₂ c₃ i j m) := by
        congr 1
        simp only [total, Preadditive.comp_add, ι_D₁, ι_D₂]
      _ = F.map (M.d₁ c₃ i j m) + F.map (M.d₂ c₃ i j m) := F.map_add
      _ = ((mapCoefficientBicomplex F M).d₁ c₃ i j m +
          (mapCoefficientBicomplex F M).d₂ c₃ i j m) ≫ totalCoefficientComponent F c₃ M m := by
        rw [Preadditive.add_comp, totalCoefficientComponent_d₁, totalCoefficientComponent_d₂]
      _ = ((mapCoefficientBicomplex F M).ιTotal c₃ i j n h ≫
          ((mapCoefficientBicomplex F M).total c₃).d n m) ≫ totalCoefficientComponent F c₃ M m := by
        congr 1
        simp only [total, Preadditive.comp_add, ι_D₁, ι_D₂]
      _ = _ := Category.assoc _ _ _

/-- **The comparison is invertible when the actual fiber coproducts
are preserved.** The hypothesis concerns the original diagrams, and each
component is their canonical coproduct comparison.

Source: derived here.
-/
def totalCoefficientIso (hF : ∀ n : I₃, PreservesColimit (Discrete.functor (fiber n)) F) :
    (mapCoefficientBicomplex F M).total c₃ ≅ (F.mapHomologicalComplex c₃).obj (M.total c₃) := by
  letI : ∀ n : I₃, IsIso ((totalCoefficientComparison F c₃ M).f n) := fun n => by
    letI := hF n
    exact inferInstanceAs (IsIso (sigmaComparison F (fiber n)))
  letI : IsIso (totalCoefficientComparison F c₃ M) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (totalCoefficientComparison F c₃ M)

@[simp] lemma totalCoefficientIso_hom
    (hF : ∀ n : I₃, PreservesColimit (Discrete.functor (fiber n)) F) :
    (totalCoefficientIso F c₃ M hF).hom = totalCoefficientComparison F c₃ M := rfl

end HomologicalComplex₂
