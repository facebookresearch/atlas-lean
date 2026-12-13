/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCDShiftedTailExactComparison

/-!
# Bounded and total computations of the same shifted truncation sequence

A genuinely bounded-below derived input has bounded-below shifted and truncated
objects. Native shift and truncation preserve the earned lower bound, so these
actual objects form a triangle in the bounded derived category. Its third map
uses the inclusion's explicit shift comparison.

The existing bounded-to-total natural isomorphism, with its actual universal
units, compares the two mapped triangles. In particular it compares their
original projections and connecting homomorphisms. The finite-CD comparison
therefore also holds for the native bounded computation on the same input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wG wC uD vD wD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

local notation "t" => DerivedCategory.TStructure.t (C := C)
local notation "PC" => (ι : Plus C ⥤ DerivedCategory C)

/-- The same shifted original object, with a lower bound earned from the bounded input. -/
def shiftedTruncationMiddle (A : Plus C) (s : ℤ) : Plus C :=
  ⟨A.obj⟦s⟧, by
    obtain ⟨a, ha⟩ := A.property
    letI : t.IsGE A.obj a := ha
    exact ⟨a - s, t.isGE_shift A.obj a s (a - s) (by omega)⟩⟩

/-- The literal upper tail retains that same earned lower bound. -/
def shiftedTruncationTail (A : Plus C) (s b : ℤ) : Plus C :=
  ⟨(t.truncLE b).obj (A.obj⟦s⟧), by
    obtain ⟨a, ha⟩ := A.property
    letI : t.IsGE A.obj a := ha
    letI : t.IsGE (A.obj⟦s⟧) (a - s) := t.isGE_shift A.obj a s (a - s) (by omega)
    refine ⟨a - s, ?_⟩
    dsimp only [Triangulated.TStructure.truncLE]
    infer_instance⟩

/-- The complementary lower truncation has the native lower bound b+1. -/
def shiftedTruncationUpper (A : Plus C) (s b : ℤ) : Plus C :=
  ⟨(t.truncGT b).obj (A.obj⟦s⟧), ⟨b + 1, t.isGE_truncGT_obj _ b (b + 1) (by omega)⟩⟩

/-- The original projection, between these same bounded objects. -/
def shiftedTruncationProjection (A : Plus C) (s b : ℤ) :
    shiftedTruncationMiddle A s ⟶ shiftedTruncationUpper A s b :=
  ObjectProperty.homMk ((t.truncGTπ b).app (A.obj⟦s⟧))

/-- The actual truncation triangle lifted to the bounded derived category.
The inclusion's shift isomorphism supplies the type of the last map. -/
def shiftedTruncationTriangle (A : Plus C) (s b : ℤ) : Triangle (Plus C) :=
  Triangle.mk
    (ObjectProperty.homMk ((t.truncLEι b).app (A.obj⟦s⟧)) :
      shiftedTruncationTail A s b ⟶ shiftedTruncationMiddle A s)
    (shiftedTruncationProjection A s b)
    (PC.preimage ((t.truncGTδLE b).app (A.obj⟦s⟧) ≫
      (PC.commShiftIso (1 : ℤ)).inv.app (shiftedTruncationTail A s b)))

/-- Inclusion recovers the same native full-derived truncation triangle. -/
def shiftedTruncationInclusionTriangleIso (A : Plus C) (s b : ℤ) :
    PC.mapTriangle.obj (shiftedTruncationTriangle A s b) ≅
      (t.triangleLEGT b).obj (A.obj⟦s⟧) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rfl) (by rfl) (by
      dsimp only [shiftedTruncationTriangle, Functor.mapTriangle, Triangle.mk_mor₃]
      simp only [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app,
        Category.comp_id, Functor.map_id, Category.id_comp])

theorem shiftedTruncationTriangle_distinguished (A : Plus C) (s b : ℤ) :
    shiftedTruncationTriangle A s b ∈ distTriang (Plus C) :=
  (PC.map_distinguished_iff _).1 (isomorphic_distinguished _
    (t.triangleLEGT_distinguished b (A.obj⟦s⟧)) _
    (shiftedTruncationInclusionTriangleIso A s b).symm)

end CategoryTheory.DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "H" => DerivedCategory.homologyFunctor D
local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh
local notation "PC" => (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
local notation "PD" => (DerivedCategory.Plus.ι : DerivedCategory.Plus D ⥤ DerivedCategory D)
local notation "BF" => F.rightDerivedFunctorPlus ⋙ PD

/-- The native bounded functor applied to the actual bounded truncation triangle. -/
def boundedShiftedTruncationTriangle (A : DerivedCategory.Plus C) (s b : ℤ) :
    Triangle (DerivedCategory D) :=
  BF.mapTriangle.obj (DerivedCategory.Plus.shiftedTruncationTriangle A s b)

theorem boundedShiftedTruncationTriangle_distinguished
    (A : DerivedCategory.Plus C) (s b : ℤ) :
    F.boundedShiftedTruncationTriangle A s b ∈ distTriang (DerivedCategory D) :=
  BF.map_distinguished _ (DerivedCategory.Plus.shiftedTruncationTriangle_distinguished A s b)

/-- The existing bounded-to-total isomorphism compares these same actual triangles. -/
def boundedShiftedTruncationTriangleIso (A : DerivedCategory.Plus C) (s b : ℤ) :
    F.boundedShiftedTruncationTriangle A s b ≅ RF.shiftedTruncationTriangle A.obj s b :=
  (Functor.mapTriangleIso F.rightDerivedFunctorPlusTotalIso).app
      (DerivedCategory.Plus.shiftedTruncationTriangle A s b) ≪≫
    (Functor.mapTriangleCompIso PC RF).app
      (DerivedCategory.Plus.shiftedTruncationTriangle A s b) ≪≫
    RF.mapTriangle.mapIso (DerivedCategory.Plus.shiftedTruncationInclusionTriangleIso A s b)

@[simp]
theorem boundedShiftedTruncationTriangleIso_hom₁ (A : DerivedCategory.Plus C) (s b : ℤ) :
    (F.boundedShiftedTruncationTriangleIso A s b).hom.hom₁ =
      F.rightDerivedFunctorPlusTotalIso.hom.app
        (DerivedCategory.Plus.shiftedTruncationTail A s b) := by
  simp [boundedShiftedTruncationTriangleIso, Functor.mapTriangleIso,
    Functor.mapTriangleCompIso, DerivedCategory.Plus.shiftedTruncationInclusionTriangleIso]

@[simp]
theorem boundedShiftedTruncationTriangleIso_hom₂ (A : DerivedCategory.Plus C) (s b : ℤ) :
    (F.boundedShiftedTruncationTriangleIso A s b).hom.hom₂ =
      F.rightDerivedFunctorPlusTotalIso.hom.app
        (DerivedCategory.Plus.shiftedTruncationMiddle A s) := by
  simp [boundedShiftedTruncationTriangleIso, Functor.mapTriangleIso,
    Functor.mapTriangleCompIso, DerivedCategory.Plus.shiftedTruncationInclusionTriangleIso]

@[simp]
theorem boundedShiftedTruncationTriangleIso_hom₃ (A : DerivedCategory.Plus C) (s b : ℤ) :
    (F.boundedShiftedTruncationTriangleIso A s b).hom.hom₃ =
      F.rightDerivedFunctorPlusTotalIso.hom.app
        (DerivedCategory.Plus.shiftedTruncationUpper A s b) := by
  simp [boundedShiftedTruncationTriangleIso, Functor.mapTriangleIso,
    Functor.mapTriangleCompIso, DerivedCategory.Plus.shiftedTruncationInclusionTriangleIso]

/-- The comparison retains the original native bounded projection. -/
@[reassoc]
theorem boundedShiftedTruncationProjection_total_square
    (A : DerivedCategory.Plus C) (s b : ℤ) :
    PD.map (F.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.shiftedTruncationProjection A s b)) ≫
        F.rightDerivedFunctorPlusTotalIso.hom.app
          (DerivedCategory.Plus.shiftedTruncationUpper A s b) =
      F.rightDerivedFunctorPlusTotalIso.hom.app
          (DerivedCategory.Plus.shiftedTruncationMiddle A s) ≫
        RF.shiftedTruncationProjection A.obj s b :=
  F.rightDerivedFunctorPlusTotalIso.hom.naturality
    (DerivedCategory.Plus.shiftedTruncationProjection A s b)

/-- The bounded connecting map becomes the same canonical total connecting map. -/
@[reassoc]
theorem boundedShiftedTruncationConnecting_total_square
    (A : DerivedCategory.Plus C) (s b n : ℤ) :
    (H n).map (F.rightDerivedFunctorPlusTotalIso.hom.app
        (DerivedCategory.Plus.shiftedTruncationUpper A s b)) ≫
        RF.shiftedTruncationConnecting A.obj s b n =
      DerivedCategory.HomologySequence.δ (F.boundedShiftedTruncationTriangle A s b)
        n (n + 1) rfl ≫
        (H (n + 1)).map (F.rightDerivedFunctorPlusTotalIso.hom.app
          (DerivedCategory.Plus.shiftedTruncationTail A s b)) := by
  simpa only [boundedShiftedTruncationTriangleIso_hom₁,
    boundedShiftedTruncationTriangleIso_hom₃] using
    DerivedCategory.HomologySequence.connecting_naturality
      (F.boundedShiftedTruncationTriangleIso A s b).hom n (n + 1) rfl

/-- The native bounded projection has the same earned finite-CD comparison. -/
theorem boundedShiftedTruncationProjection_isIso
    (A : DerivedCategory.Plus C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsIso ((H n).map (PD.map (F.rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.shiftedTruncationProjection A s b)))) :=
  (NatIso.isIso_map_iff (isoWhiskerRight F.rightDerivedFunctorPlusTotalIso (H n))
    (DerivedCategory.Plus.shiftedTruncationProjection A s b)).2
      (F.canonicalShiftedTruncationProjection_isIso A.obj s b d hF n hn)

end CategoryTheory.Functor
