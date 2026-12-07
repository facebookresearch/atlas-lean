/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCDShiftedTailExactComparison

/-!
# Finite cohomological dimension of sequential canonical derivation

The existing total right-derived functors are composed in their actual derived
categories. The first finite-CD estimate earns an upper bound b+dF on the
intermediate object; the second estimate earns b+dF+dG on the final object.
Neither object needs a lower bound. Native truncation earns the input bound
for the literal shift-first upper tail, and the actual mapped distinguished
triangle earns its projection comparison by homology exactness.

These bounds concern sequential derivation. Identification with the total
derived functor of the ordinary coefficient composite requires computation
on the actual intermediate models and is treated separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD uE vE wE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "RG" => HomotopyCategory.KInjectiveResolution.totalRightDerived D
  (G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "H" => DerivedCategory.homologyFunctor E
local notation "tC" => DerivedCategory.TStructure.t (C := C)

/-- Sequential application of the two existing canonical total right-derived functors. -/
abbrev canonicalSequentialRightDerivedFunctor : DerivedCategory C ⥤ DerivedCategory E :=
  RF ⋙ RG

/-- Each of the two existing finite-CD factories earns its own intermediate bound. -/
theorem canonicalSequentialRightDerived_isLE
    (A : DerivedCategory C) (b : ℤ) [A.IsLE b] (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    ((canonicalSequentialRightDerivedFunctor F G).obj A).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI := F.canonicalTotalRightDerived_isLE A b dF hF
  have h := G.canonicalTotalRightDerived_isLE (RF.obj A) (b + (dF : ℤ)) dG hG
  simpa only [Nat.cast_add, add_assoc] using h

/-- The composed upper bound gives zero cohomology in every strict upper degree. -/
theorem canonicalSequentialRightDerived_isZero_above
    (A : DerivedCategory C) (b : ℤ) [A.IsLE b] (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    IsZero ((H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj A)) := by
  letI := canonicalSequentialRightDerived_isLE F G A b dF dG hF hG
  exact ((canonicalSequentialRightDerivedFunctor F G).obj A).
    isZero_of_isLE (b + ((dF + dG : ℕ) : ℤ)) n hn

/-- The native upper truncation of the original shifted input earns the initial bound. -/
theorem canonicalSequentialShiftedTail_isLE
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    ((canonicalSequentialRightDerivedFunctor F G).obj ((tC.truncLE b).obj (A⟦s⟧))).
      IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI : ((tC.truncLE b).obj (A⟦s⟧)).IsLE b := inferInstance
  exact canonicalSequentialRightDerived_isLE F G _ b dF dG hF hG

/-- Vanishing is earned on that same literal shifted upper-tail object. -/
theorem canonicalSequentialShiftedTail_isZero_above
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    IsZero ((H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj
      ((tC.truncLE b).obj (A⟦s⟧)))) := by
  letI := canonicalSequentialShiftedTail_isLE F G A s b dF dG hF hG
  exact ((canonicalSequentialRightDerivedFunctor F G).obj
    ((tC.truncLE b).obj (A⟦s⟧))).isZero_of_isLE _ n hn

/-- The actual connecting homomorphism vanishes into the next earned zero tail group. -/
theorem canonicalSequentialShiftedTail_connecting_zero
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n + 1) :
    (canonicalSequentialRightDerivedFunctor F G).shiftedTruncationConnecting A s b n = 0 :=
  (canonicalSequentialShiftedTail_isZero_above F G A s b dF dG hF hG
    (n + 1) hn).eq_of_tgt _ _

/-- Native homology exactness earns an epimorphism of the actual composed projection. -/
theorem canonicalSequentialShiftedTail_projection_epi
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n + 1) :
    Epi ((H n).map
      ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A s b)) :=
  (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff
    ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationTriangle A s b)
    ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationTriangle_distinguished A s b)
    n (n + 1) rfl).2
      (canonicalSequentialShiftedTail_connecting_zero F G A s b dF dG hF hG n hn)

/-- The actual composed projection is mono above the earned first tail bound. -/
theorem canonicalSequentialShiftedTail_projection_mono
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    Mono ((H n).map
      ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A s b)) :=
  (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff
    ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationTriangle A s b)
    ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationTriangle_distinguished A s b)
    n).2 ((canonicalSequentialShiftedTail_isZero_above F G A s b dF dG hF hG n hn).
      eq_of_src _ _)

/-- The comparison is earned from both sides of the actual truncation sequence. -/
theorem canonicalSequentialShiftedTail_projection_isIso
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    IsIso ((H n).map
      ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A s b)) := by
  letI := canonicalSequentialShiftedTail_projection_mono F G A s b dF dG hF hG n hn
  letI := canonicalSequentialShiftedTail_projection_epi F G A s b dF dG hF hG n (by omega)
  exact isIso_of_mono_of_epi _

/-- The actual projection isomorphism, constructed after earning the composed bound. -/
def canonicalSequentialShiftedTailProjectionIso
    (A : DerivedCategory C) (s b : ℤ) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    (H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj (A⟦s⟧)) ≅
      (H n).obj ((canonicalSequentialRightDerivedFunctor F G).obj
        ((tC.truncGT b).obj (A⟦s⟧))) := by
  letI := canonicalSequentialShiftedTail_projection_isIso F G A s b dF dG hF hG n hn
  exact asIso ((H n).map
    ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A s b))

/-- Total dimension at most three gives both required projection isomorphisms. -/
theorem canonicalSequentialShiftTwoTruncNegOne_dimensionThree
    (A : DerivedCategory C) (dF dG : ℕ) (hd : dF + dG ≤ 3)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    IsIso ((H 3).map
      ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A 2 (-1))) ∧
    IsIso ((H 4).map
      ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A 2 (-1))) := by
  constructor
  · exact canonicalSequentialShiftedTail_projection_isIso F G A 2 (-1)
      dF dG hF hG 3 (by omega)
  · exact canonicalSequentialShiftedTail_projection_isIso F G A 2 (-1)
      dF dG hF hG 4 (by omega)

/-- Total dimension at most four gives degree-four comparison and degree-three surjectivity. -/
theorem canonicalSequentialShiftTwoTruncNegOne_dimensionFour
    (A : DerivedCategory C) (dF dG : ℕ) (hd : dF + dG ≤ 4)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    IsIso ((H 4).map
      ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A 2 (-1))) ∧
    Epi ((H 3).map
      ((canonicalSequentialRightDerivedFunctor F G).shiftedTruncationProjection A 2 (-1))) := by
  constructor
  · exact canonicalSequentialShiftedTail_projection_isIso F G A 2 (-1)
      dF dG hF hG 4 (by omega)
  · exact canonicalSequentialShiftedTail_projection_epi F G A 2 (-1)
      dF dG hF hG 3 (by omega)

end CategoryTheory.Functor
