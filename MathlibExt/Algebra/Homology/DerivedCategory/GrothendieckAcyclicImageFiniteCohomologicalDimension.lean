/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckAcyclicImageModelMaps

/-!
# Finite cohomological dimension under injective-to-acyclic composition

The weaker acyclic-image hypothesis earns the actual bounded native
composition comparison. The existing ordinary-single cohomology computation
then earns finite cohomological dimension dF+dG for the ordinary composite.
This earned estimate feeds the existing full-derived finite-CD factory; it
does not presume an unbounded composition isomorphism.

The two individual finite-CD estimates are explicit. Shift-first tail
vanishing and projection comparisons retain the exact degree-three versus
degree-four boundary of the earned sum.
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
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

local notation "RFG" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  ((F ⋙ G).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "H" => DerivedCategory.homologyFunctor E
local notation "tC" => DerivedCategory.TStructure.t (C := C)

/-- The actual bounded acyclic-image comparison transports the independently earned sequential bound. -/
theorem grothendieckComposite_bounded_cochain_isLE
    (hFG : InjectivesMapToRightAcyclic F G) (K : CochainComplex C ℤ)
    (a b : ℤ) [K.IsGE a] [K.IsLE b] (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj (DerivedCategory.Q.obj K)).IsLE (b + ((dF + dG : ℕ) : ℤ)) := by
  letI := grothendieck_composition_isIso_bounded_cochain F G hFG K a
  letI := canonicalSequentialRightDerived_isLE F G (DerivedCategory.Q.obj K) b dF dG hF hG
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (asIso ((canonicalRightDerivedCompositionMap F G).app (DerivedCategory.Q.obj K))).symm _

/-- Ordinary positive derived vanishing for the composite is earned on the actual native single model. -/
theorem rightDerivedVanishingAbove_comp_of_injective_acyclic_images
    (hFG : InjectivesMapToRightAcyclic F G) (dF dG : ℕ)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (F ⋙ G).RightDerivedVanishingAbove (dF + dG) := by
  intro X n hn
  let K := (CochainComplex.singleFunctor C 0).obj X
  letI := grothendieckComposite_bounded_cochain_isLE F G hFG K 0 0 dF dG hF hG
  have hz : IsZero ((H (n : ℤ)).obj
      (RFG.obj ((DerivedCategory.singleFunctor C 0).obj X))) := by
    change IsZero ((H (n : ℤ)).obj (RFG.obj (DerivedCategory.Q.obj K)))
    exact (RFG.obj (DerivedCategory.Q.obj K)).isZero_of_isLE
      (0 + ((dF + dG : ℕ) : ℤ)) (n : ℤ) (by exact_mod_cast hn)
  exact IsZero.of_iso hz (canonicalRightDerivedCompositeSingleCohomologyIso F G X n)

/-- The earned ordinary estimate feeds the existing full factory without a lower-bound hypothesis. -/
theorem grothendieckComposite_isLE
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (b : ℤ) [A.IsLE b]
    (dF dG : ℕ) (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj A).IsLE (b + ((dF + dG : ℕ) : ℤ)) :=
  (F ⋙ G).canonicalTotalRightDerived_isLE A b (dF + dG)
    (rightDerivedVanishingAbove_comp_of_injective_acyclic_images F G hFG dF dG hF hG)

/-- Every strict-upper cohomology degree of that actual ordinary-composite output vanishes. -/
theorem grothendieckComposite_isZero_above
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (b : ℤ) [A.IsLE b]
    (dF dG : ℕ) (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    IsZero ((H n).obj (RFG.obj A)) := by
  letI := grothendieckComposite_isLE F G hFG A b dF dG hF hG
  exact (RFG.obj A).isZero_of_isLE _ n hn

/-- The literal shift-first upper truncation supplies the actual input bound. -/
theorem grothendieckComposite_shiftedTail_isLE
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (s b : ℤ)
    (dF dG : ℕ) (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    (RFG.obj ((tC.truncLE b).obj (A⟦s⟧))).IsLE (b + ((dF + dG : ℕ) : ℤ)) :=
  grothendieckComposite_isLE F G hFG ((tC.truncLE b).obj (A⟦s⟧)) b dF dG hF hG

/-- Under total dimension at most three, the actual ordinary-composite literal tail has H3/H4 zero. -/
theorem grothendieckComposite_shiftTwoTruncNegOne_dimensionThree
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C)
    (dF dG : ℕ) (hd : dF + dG ≤ 3)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    IsZero ((H 3).obj (RFG.obj ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) ∧
      IsZero ((H 4).obj (RFG.obj ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  ⟨grothendieckComposite_isZero_above F G hFG ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧))
      (-1) dF dG hF hG 3 (by omega),
    grothendieckComposite_isZero_above F G hFG ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧))
      (-1) dF dG hF hG 4 (by omega)⟩

/-- At total dimension at most four the earned ordinary-composite tail vanishing is H4. -/
theorem grothendieckComposite_shiftTwoTruncNegOne_dimensionFour
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C)
    (dF dG : ℕ) (hd : dF + dG ≤ 4)
    (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG) :
    IsZero ((H 4).obj (RFG.obj ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  grothendieckComposite_isZero_above F G hFG ((tC.truncLE (-1)).obj (A⟦(2 : ℤ)⟧))
    (-1) dF dG hF hG 4 (by omega)

/-- The actual ordinary-composite truncation projection retains the same strict-upper comparison. -/
theorem grothendieckComposite_shiftedTail_projection_isIso
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (s b : ℤ)
    (dF dG : ℕ) (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n) :
    IsIso ((H n).map (RFG.shiftedTruncationProjection A s b)) :=
  (F ⋙ G).canonicalShiftedTruncationProjection_isIso A s b (dF + dG)
    (rightDerivedVanishingAbove_comp_of_injective_acyclic_images F G hFG dF dG hF hG) n hn

/-- The last exact-sequence bound earns an epimorphism one degree earlier, including H3 at total dimension four. -/
theorem grothendieckComposite_shiftedTail_projection_epi
    (hFG : InjectivesMapToRightAcyclic F G) (A : DerivedCategory C) (s b : ℤ)
    (dF dG : ℕ) (hF : F.RightDerivedVanishingAbove dF) (hG : G.RightDerivedVanishingAbove dG)
    (n : ℤ) (hn : b + ((dF + dG : ℕ) : ℤ) < n + 1) :
    Epi ((H n).map (RFG.shiftedTruncationProjection A s b)) :=
  (F ⋙ G).canonicalShiftedTruncationProjection_epi A s b (dF + dG)
    (rightDerivedVanishingAbove_comp_of_injective_acyclic_images F G hFG dF dG hF hG) n hn

/-- A naturally isomorphic first coefficient functor has the same injective-to-acyclic property. -/
theorem injectivesMapToRightAcyclic_of_firstFunctorIso
    {F' : C ⥤ D} [F'.Additive] (e : F ≅ F') (hFG : InjectivesMapToRightAcyclic F G) :
    InjectivesMapToRightAcyclic F' G :=
  fun I hI => positiveRightDerivedAcyclic_of_iso G (e.app I) (hFG I hI)

end CategoryTheory.Functor
