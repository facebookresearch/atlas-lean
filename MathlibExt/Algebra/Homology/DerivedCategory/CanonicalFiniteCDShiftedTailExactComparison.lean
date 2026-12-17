/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedTruncationHomologySequence
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalDerivedCoefficientComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCDUpperTailMaps

/-!
# Finite-CD comparison through the shifted truncation sequence

The actual total right-derived functor sends the native shifted truncation
triangle to a distinguished triangle. Finite cohomological dimension earns the
upper bound `b+d` on its first object. Exactness then makes the actual projection
epimorphic when `b+d < n+1`, and an isomorphism when `b+d < n`.

The comparison is the isomorphism of this actual projection, obtained after
those bounds and exactness. It is natural in the original input and coefficient
functor. For shift two and cut minus one, dimension at most three gives the
degree-three and degree-four comparisons. Dimension at most four gives the
degree-four comparison and a degree-three epimorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wG wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "t" => DerivedCategory.TStructure.t (C := C)
local notation "H" => DerivedCategory.homologyFunctor D
local notation "Fh" => F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Fh

/-- The connecting map vanishes into the next tail group above its earned bound. -/
theorem canonicalShiftedTruncationConnecting_zero_above
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n + 1) :
    RF.shiftedTruncationConnecting A s b n = 0 :=
  (F.canonicalShiftedUpperTail_isZero_above A s b d hF (n + 1) hn).eq_of_tgt _ _

/-- Exactness and the next tail bound earn surjectivity of the actual projection. -/
theorem canonicalShiftedTruncationProjection_epi
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n + 1) :
    Epi ((H n).map (RF.shiftedTruncationProjection A s b)) :=
  (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff (RF.shiftedTruncationTriangle A s b)
    (RF.shiftedTruncationTriangle_distinguished A s b) n (n + 1) rfl).2
      (F.canonicalShiftedTruncationConnecting_zero_above A s b d hF n hn)

/-- The first tail group vanishes above its earned bound, giving injectivity. -/
theorem canonicalShiftedTruncationProjection_mono
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    Mono ((H n).map (RF.shiftedTruncationProjection A s b)) :=
  (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff (RF.shiftedTruncationTriangle A s b)
    (RF.shiftedTruncationTriangle_distinguished A s b) n).2
      (F.canonicalShiftedUpperTail_inclusion_zero_above A s b d hF n hn)

/-- Both sides of exactness earn invertibility of the original projection. -/
theorem canonicalShiftedTruncationProjection_isIso
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsIso ((H n).map (RF.shiftedTruncationProjection A s b)) := by
  letI := F.canonicalShiftedTruncationProjection_mono A s b d hF n hn
  letI := F.canonicalShiftedTruncationProjection_epi A s b d hF n (by omega)
  exact isIso_of_mono_of_epi _

/-- Comparison earned from the actual projection and the finite-CD hypotheses. -/
def canonicalShiftedTruncationProjectionIso
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    (H n).obj (RF.obj (A⟦s⟧)) ≅
      (H n).obj (RF.obj ((t.truncGT b).obj (A⟦s⟧))) := by
  letI := F.canonicalShiftedTruncationProjection_isIso A s b d hF n hn
  exact asIso ((H n).map (RF.shiftedTruncationProjection A s b))

@[simp]
theorem canonicalShiftedTruncationProjectionIso_hom
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    (F.canonicalShiftedTruncationProjectionIso A s b d hF n hn).hom =
      (H n).map (RF.shiftedTruncationProjection A s b) := rfl

/-- The earned comparison reads the actual map of the shifted original input. -/
@[reassoc]
theorem canonicalShiftedTruncationProjectionIso_naturality
    {A B : DerivedCategory C} (f : A ⟶ B) (s b : ℤ) (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (hn : b + (d : ℤ) < n) :
    (H n).map (RF.map ((shiftFunctor (DerivedCategory C) s).map f)) ≫
        (F.canonicalShiftedTruncationProjectionIso B s b d hF n hn).hom =
      (F.canonicalShiftedTruncationProjectionIso A s b d hF n hn).hom ≫
        (H n).map (RF.map ((t.truncGT b).map
          ((shiftFunctor (DerivedCategory C) s).map f))) := by
  simpa only [canonicalShiftedTruncationProjectionIso_hom, Functor.map_comp] using
    congrArg (H n).map (RF.shiftedTruncationProjection_naturality f s b)

/-- The inverse comparison also transports the same actual original map. -/
@[reassoc]
theorem canonicalShiftedTruncationProjectionIso_inv_naturality
    {A B : DerivedCategory C} (f : A ⟶ B) (s b : ℤ) (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (hn : b + (d : ℤ) < n) :
    (H n).map (RF.map ((t.truncGT b).map
        ((shiftFunctor (DerivedCategory C) s).map f))) ≫
        (F.canonicalShiftedTruncationProjectionIso B s b d hF n hn).inv =
      (F.canonicalShiftedTruncationProjectionIso A s b d hF n hn).inv ≫
        (H n).map (RF.map ((shiftFunctor (DerivedCategory C) s).map f)) := by
  apply (cancel_mono
    (F.canonicalShiftedTruncationProjectionIso B s b d hF n hn).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    canonicalShiftedTruncationProjectionIso_naturality, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- At dimension at most three, both required degrees use the original projection. -/
theorem canonicalShiftTwoTruncNegOneProjection_dimensionThree
    (A : DerivedCategory C) (d : ℕ) (hd : d ≤ 3) (hF : F.RightDerivedVanishingAbove d) :
    IsIso ((H 3).map (RF.shiftedTruncationProjection A 2 (-1))) ∧
      IsIso ((H 4).map (RF.shiftedTruncationProjection A 2 (-1))) :=
  ⟨F.canonicalShiftedTruncationProjection_isIso A 2 (-1) 3 (hF.mono hd) 3 (by decide),
    F.canonicalShiftedTruncationProjection_isIso A 2 (-1) 3 (hF.mono hd) 4 (by decide)⟩

/-- Dimension at most four earns the degree-four comparison. -/
theorem canonicalShiftTwoTruncNegOneProjection_dimensionFour
    (A : DerivedCategory C) (d : ℕ) (hd : d ≤ 4) (hF : F.RightDerivedVanishingAbove d) :
    IsIso ((H 4).map (RF.shiftedTruncationProjection A 2 (-1))) :=
  F.canonicalShiftedTruncationProjection_isIso A 2 (-1) 4 (hF.mono hd) 4 (by decide)

/-- At dimension four exactness still earns an actual degree-three epimorphism. -/
theorem canonicalShiftTwoTruncNegOneProjection_dimensionFour_degreeThree_epi
    (A : DerivedCategory C) (d : ℕ) (hd : d ≤ 4) (hF : F.RightDerivedVanishingAbove d) :
    Epi ((H 3).map (RF.shiftedTruncationProjection A 2 (-1))) :=
  F.canonicalShiftedTruncationProjection_epi A 2 (-1) 4 (hF.mono hd) 3 (by decide)

variable {F} {G : C ⥤ D} [G.Additive] (τ : F ⟶ G)

local notation "Gh" => G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C Gh

/-- The actual derived coefficient map commutes with the connecting maps of the sequence. -/
@[reassoc]
theorem canonicalShiftedTruncationConnecting_coefficient_naturality
    (A : DerivedCategory C) (s b n : ℤ) :
    (H n).map (τ.canonicalTotalRightDerivedCoefficientMap.app
        ((t.truncGT b).obj (A⟦s⟧))) ≫ RG.shiftedTruncationConnecting A s b n =
      RF.shiftedTruncationConnecting A s b n ≫
        (H (n + 1)).map (τ.canonicalTotalRightDerivedCoefficientMap.app
          ((t.truncLE b).obj (A⟦s⟧))) :=
  shiftedTruncationConnecting_coefficient_naturality
    τ.canonicalTotalRightDerivedCoefficientMap A s b n

/-- Independently earned finite-CD comparisons preserve the same coefficient transformation. -/
@[reassoc]
theorem canonicalShiftedTruncationProjectionIso_coefficient_naturality
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hnF : b + (dF : ℤ) < n) (hnG : b + (dG : ℤ) < n) :
    (H n).map (τ.canonicalTotalRightDerivedCoefficientMap.app (A⟦s⟧)) ≫
        (G.canonicalShiftedTruncationProjectionIso A s b dG hG n hnG).hom =
      (F.canonicalShiftedTruncationProjectionIso A s b dF hF n hnF).hom ≫
        (H n).map (τ.canonicalTotalRightDerivedCoefficientMap.app
          ((t.truncGT b).obj (A⟦s⟧))) := by
  simpa only [canonicalShiftedTruncationProjectionIso_hom, Functor.map_comp] using
    congrArg (H n).map (shiftedTruncationProjection_coefficient_naturality
      τ.canonicalTotalRightDerivedCoefficientMap A s b)

end CategoryTheory.Functor
