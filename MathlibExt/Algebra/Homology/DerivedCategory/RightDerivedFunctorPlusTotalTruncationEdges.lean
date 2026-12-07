/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalSingleComparison
public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.TruncationMaps

/-!
# Smart-truncation edges in total derived cohomology

Let F be additive between abelian categories with derived categories, with C
Grothendieck abelian and having enough injectives. Global K-injective resolutions
in C define the total right-derived functor. The smart-truncation inclusion and
projection in the bounded-below derived category are mapped by that functor.
Naturality of the bounded-to-total comparison identifies their cohomology maps
with the corresponding bounded spectral-sequence maps.

Horizontal formulas require connective inputs and nonnegative degrees. Vertical
formulas require a cohomological lower bound K.IsGE b and retain every integer
degree. The single-object-to-lower-truncation isomorphism is obtained from its
map and the same comparison; no edge isomorphism is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "R" => F.canonicalTotalRightDerivedOnPlus
local notation "P" => F.rightDerivedFunctorPlus
local notation "HP" => DerivedCategory.Plus.homologyFunctor D
local notation "HT" => DerivedCategory.homologyFunctor D
local notation "HC" => DerivedCategory.Plus.homologyFunctor C
local notation "S" => DerivedCategory.Plus.singleFunctor C
local notation "t" => DerivedCategory.Plus.TStructure.t (C := C)
local notation "δ" => F.rightDerivedFunctorPlusTotalCohomologyIso

/-- The literal image of the lower projection under canonical total cohomology. -/
def canonicalTotalTruncGEHomologyMap (K : DerivedCategory.Plus C) (n : ℤ) :
    (HT n).obj (R.obj K) ⟶ (HT n).obj (R.obj ((t.truncGE n).obj K)) :=
  (HT n).map (R.map ((t.truncGEπ n).app K))

/-- The literal image of the upper inclusion under canonical total cohomology. -/
def canonicalTotalTruncLEHomologyMap (K : DerivedCategory.Plus C) (n : ℤ) :
    (HT n).obj (R.obj ((t.truncLE 0).obj K)) ⟶ (HT n).obj (R.obj K) :=
  (HT n).map (R.map ((t.truncLEι 0).app K))

/-- Both ends of the lower-truncation map transport through the same bounded-to-total comparison. -/
theorem canonicalTotalTruncGEHomologyMap_transport (K : DerivedCategory.Plus C) (n : ℤ) :
    F.canonicalTotalTruncGEHomologyMap K n =
      (δ K n).inv ≫ (HP n).map ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) ≫
        (δ ((t.truncGE n).obj K) n).hom := by
  exact F.canonicalTotalCohomologyMap_transport ((t.truncGEπ n).app K) n

/-- Both ends of the upper-truncation map transport through the same bounded-to-total comparison. -/
theorem canonicalTotalTruncLEHomologyMap_transport (K : DerivedCategory.Plus C) (n : ℤ) :
    F.canonicalTotalTruncLEHomologyMap K n =
      (δ ((t.truncLE 0).obj K) n).inv ≫
        (HP n).map (P.map ((t.truncLEι 0).app K)) ≫ (δ K n).hom :=
  F.canonicalTotalCohomologyMap_transport ((t.truncLEι 0).app K) n

/-- The lower-truncation map remains natural in the original bounded derived map. -/
@[reassoc]
theorem canonicalTotalTruncGEHomologyMap_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ) :
    (HT n).map (R.map f) ≫ F.canonicalTotalTruncGEHomologyMap L n =
      F.canonicalTotalTruncGEHomologyMap K n ≫ (HT n).map (R.map ((t.truncGE n).map f)) := by
  let Q := R ⋙ HT n
  change Q.map f ≫ Q.map ((t.truncGEπ n).app L) =
    Q.map ((t.truncGEπ n).app K) ≫ Q.map ((t.truncGE n).map f)
  rw [← Q.map_comp, ← Q.map_comp, (t.truncGEπ n).naturality f]

/-- The upper-truncation map remains natural in the original bounded derived map. -/
@[reassoc]
theorem canonicalTotalTruncLEHomologyMap_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ) :
    (HT n).map (R.map ((t.truncLE 0).map f)) ≫ F.canonicalTotalTruncLEHomologyMap L n =
      F.canonicalTotalTruncLEHomologyMap K n ≫ (HT n).map (R.map f) := by
  let Q := R ⋙ HT n
  change Q.map ((t.truncLE 0).map f) ≫ Q.map ((t.truncLEι 0).app L) =
    Q.map ((t.truncLEι 0).app K) ≫ Q.map f
  rw [← Q.map_comp, ← Q.map_comp, (t.truncLEι 0).naturality f]

section Horizontal

/-- The same horizontal infinity factor, with its total abutment chart. -/
def canonicalTotalTruncLEHomologyInfinityFactor
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    (HT (n : ℤ)).obj (R.obj ((t.truncLE 0).obj K)) ⟶ (HT (n : ℤ)).obj (R.obj K) :=
  (δ ((t.truncLE 0).obj K) (n : ℤ)).inv ≫
    F.rightDerivedFunctorPlusTruncLEHomologyInfinityFactor n K ≫ (δ K (n : ℤ)).hom

/-- The literal canonical total upper-truncation map is the transported infinity factor. -/
theorem canonicalTotalTruncLEHomologyMap_eq_infinityFactor
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.canonicalTotalTruncLEHomologyMap K (n : ℤ) =
      F.canonicalTotalTruncLEHomologyInfinityFactor K n := by
  rw [canonicalTotalTruncLEHomologyMap_transport,
    F.rightDerivedFunctorPlusTruncLEHomologyMap_eq_infinityFactor n K]
  rfl

/-- The horizontal map uses the ordinary singleton comparison and inclusion. -/
def canonicalTotalHorizontalEdge (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerived n).obj ((HC 0).obj K) ⟶ (HT (n : ℤ)).obj (R.obj K) :=
  (F.canonicalTotalSingleOrdinaryIso n ((HC 0).obj K)).inv ≫
    (HT (n : ℤ)).map (R.map (DerivedCategory.Plus.singleH0Inclusion K))

/-- The horizontal singleton map is the same edge with its bounded-to-total abutment chart. -/
theorem canonicalTotalHorizontalEdge_transport
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.canonicalTotalHorizontalEdge n K =
      F.rightDerivedFunctorPlusHorizontalEdge n K ≫ (δ K (n : ℤ)).hom := by
  have h := F.rightDerivedFunctorPlusTotalCohomologyIso_naturality
    (DerivedCategory.Plus.singleH0Inclusion K) (n : ℤ)
  dsimp only [canonicalTotalHorizontalEdge, canonicalTotalSingleOrdinaryIso,
    Iso.trans_inv, Iso.symm_inv, rightDerivedFunctorPlusHorizontalEdge]
  rw [Category.assoc, ← h, ← Category.assoc]

/-- The same original E2 map and infinity/graded maps now land in canonical total cohomology. -/
def canonicalTotalHorizontalInfinityEdge (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerived n).obj ((HC 0).obj K) ⟶ (HT (n : ℤ)).obj (R.obj K) :=
  (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv ≫
    F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n ≫
      (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 n 0).hom ≫
        F.rightDerivedFunctorPlusHorizontalGradedToTotal n K ≫ (δ K (n : ℤ)).hom

/-- The literal horizontal singleton/upper-truncation composite equals that same infinity edge. -/
theorem canonicalTotalHorizontalTruncation_eq_infinityEdge
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.canonicalTotalSingleOrdinaryIso n ((HC 0).obj K)).inv ≫
        (HT (n : ℤ)).map (R.map (DerivedCategory.Plus.singleH0TruncLEIso K).hom) ≫
        F.canonicalTotalTruncLEHomologyMap K (n : ℤ) =
      F.canonicalTotalHorizontalInfinityEdge n K := by
  have hm : (HT (n : ℤ)).map (R.map (DerivedCategory.Plus.singleH0TruncLEIso K).hom) ≫
      F.canonicalTotalTruncLEHomologyMap K (n : ℤ) =
      (HT (n : ℤ)).map (R.map (DerivedCategory.Plus.singleH0Inclusion K)) := by
    simp only [canonicalTotalTruncLEHomologyMap, ← (HT (n : ℤ)).map_comp,
      ← R.map_comp, DerivedCategory.Plus.singleH0Inclusion]
  calc
    _ = F.canonicalTotalHorizontalEdge n K := by
      simpa only [canonicalTotalHorizontalEdge, Category.assoc] using
        congrArg (fun a ↦ (F.canonicalTotalSingleOrdinaryIso n ((HC 0).obj K)).inv ≫ a) hm
    _ = F.canonicalTotalHorizontalInfinityEdge n K := by
      rw [canonicalTotalHorizontalEdge_transport,
        F.rightDerivedFunctorPlusHorizontalEdge_eq_infinityFactor K n]
      simp only [canonicalTotalHorizontalInfinityEdge, Category.assoc]

/-- The total horizontal edge retains the ordinary-derived coefficient and original input maps. -/
@[reassoc]
theorem canonicalTotalHorizontalEdge_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (F.rightDerived n).map ((HC 0).map f) ≫ F.canonicalTotalHorizontalEdge n L =
      F.canonicalTotalHorizontalEdge n K ≫ (HT (n : ℤ)).map (R.map f) := by
  rw [F.canonicalTotalHorizontalEdge_transport n L, F.canonicalTotalHorizontalEdge_transport n K]
  calc
    _ = ((F.rightDerived n).map ((HC 0).map f) ≫
        F.rightDerivedFunctorPlusHorizontalEdge n L) ≫ (δ L (n : ℤ)).hom :=
      (Category.assoc _ _ _).symm
    _ = (F.rightDerivedFunctorPlusHorizontalEdge n K ≫
        (HP (n : ℤ)).map (P.map f)) ≫ (δ L (n : ℤ)).hom := by
      rw [F.rightDerivedFunctorPlusHorizontalEdge_naturality n f]
    _ = F.rightDerivedFunctorPlusHorizontalEdge n K ≫
        ((δ K (n : ℤ)).hom ≫ (HT (n : ℤ)).map (R.map f)) := by
      rw [Category.assoc, F.rightDerivedFunctorPlusTotalCohomologyIso_naturality f]
    _ = _ := (Category.assoc _ _ _).symm

/-- The degree-zero horizontal edge and singleton unit retain the same literal map. -/
@[reassoc]
theorem canonicalTotalHorizontalEdge_zero_unit (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.toRightDerivedZero.app ((HC 0).obj K) ≫ F.canonicalTotalHorizontalEdge 0 K =
      F.canonicalTotalSingleUnit 0 ((HC 0).obj K) ≫
        (HT 0).map (R.map (DerivedCategory.Plus.singleH0Inclusion K)) := by
  rw [← F.canonicalTotalSingleUnit_zero_comp_ordinaryIso ((HC 0).obj K)]
  simp only [canonicalTotalHorizontalEdge, Category.assoc, Iso.hom_inv_id_assoc]

end Horizontal

section Vertical

variable [PreservesFiniteLimits F]

/-- The same singleton-to-lower-truncation comparison, transported through P1. -/
def canonicalTotalSingleToTruncGEHomologyIso (n : ℤ) (K : DerivedCategory.Plus C) :
    (HT n).obj (R.obj ((S n).obj ((HC n).obj K))) ≅
      (HT n).obj (R.obj ((t.truncGE n).obj K)) :=
  (δ ((S n).obj ((HC n).obj K)) n).symm ≪≫
    F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K ≪≫ (δ ((t.truncGE n).obj K) n)

/-- Its forward morphism is literally the total derived image of the single map. -/
theorem canonicalTotalSingleToTruncGEHomologyIso_hom (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.canonicalTotalSingleToTruncGEHomologyIso n K).hom =
      (HT n).map (R.map ((DerivedCategory.Plus.homologyToTruncGE n).app K)) := by
  rw [F.canonicalTotalCohomologyMap_transport]
  simp only [canonicalTotalSingleToTruncGEHomologyIso, Iso.trans_hom, Iso.symm_hom,
    F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_hom]

/-- Naturality retains the cohomology-sheaf map and truncated derived input map. -/
@[reassoc]
theorem canonicalTotalSingleToTruncGEHomologyIso_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (HT n).map (R.map ((S n).map ((HC n).map f))) ≫
        (F.canonicalTotalSingleToTruncGEHomologyIso n L).hom =
      (F.canonicalTotalSingleToTruncGEHomologyIso n K).hom ≫
        (HT n).map (R.map ((t.truncGE n).map f)) := by
  rw [F.canonicalTotalSingleToTruncGEHomologyIso_hom,
    F.canonicalTotalSingleToTruncGEHomologyIso_hom]
  let Q := R ⋙ HT n
  change Q.map ((S n).map ((HC n).map f)) ≫
      Q.map ((DerivedCategory.Plus.homologyToTruncGE n).app L) =
    Q.map ((DerivedCategory.Plus.homologyToTruncGE n).app K) ≫ Q.map ((t.truncGE n).map f)
  rw [← Q.map_comp, ← Q.map_comp, DerivedCategory.Plus.homologyToTruncGE_naturality n f]

/-- The inverse single chart and actual-unit normalization give the literal total vertical edge. -/
def canonicalTotalVerticalEdge (n : ℤ) (K : DerivedCategory.Plus C) :
    (HT n).obj (R.obj K) ⟶ F.obj ((HC n).obj K) :=
  F.canonicalTotalTruncGEHomologyMap K n ≫
    (F.canonicalTotalSingleToTruncGEHomologyIso n K).inv ≫
      (F.canonicalTotalSingleHomologyIsoSelf n ((HC n).obj K)).hom

/-- The normalized vertical composite is the same edge through its bounded-to-total chart. -/
theorem canonicalTotalVerticalEdge_transport (n : ℤ) (K : DerivedCategory.Plus C) :
    F.canonicalTotalVerticalEdge n K =
      (δ K n).inv ≫ F.rightDerivedFunctorPlusVerticalEdge n K := by
  rw [canonicalTotalVerticalEdge, canonicalTotalTruncGEHomologyMap_transport]
  simp only [canonicalTotalSingleToTruncGEHomologyIso, canonicalTotalSingleHomologyIsoSelf,
    Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_app_assoc]
  rw [F.rightDerivedFunctorPlusVerticalEdge_eq]
  simp only [Category.assoc]

/-- The same inverse-page-tower infinity edge, on the lower-bound domain. -/
def canonicalTotalVerticalInfinityEdge (K : DerivedCategory.Plus C) (b : ℤ)
    [K.IsGE b] (n : ℤ) : (HT n).obj (R.obj K) ⟶ F.obj ((HC n).obj K) :=
  (δ K n).inv ≫ F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge K b n

/-- The literal total projection and inverse singleton/unit charts equal that same infinity edge. -/
theorem canonicalTotalVerticalTruncation_eq_infinityEdge
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    F.canonicalTotalTruncGEHomologyMap K n ≫
        (F.canonicalTotalSingleToTruncGEHomologyIso n K).inv ≫
        (F.canonicalTotalSingleHomologyIsoSelf n ((HC n).obj K)).hom =
      F.canonicalTotalVerticalInfinityEdge K b n := by
  change F.canonicalTotalVerticalEdge n K = _
  rw [canonicalTotalVerticalEdge_transport, canonicalTotalVerticalInfinityEdge,
    F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge K b n]

/-- The same original lower-truncation infinity factor with both bounded-to-total charts. -/
def canonicalTotalTruncGEHomologyInfinityFactor (K : DerivedCategory.Plus C) (b : ℤ)
    [K.IsGE b] (n : ℤ) :
    (HT n).obj (R.obj K) ⟶ (HT n).obj (R.obj ((t.truncGE n).obj K)) :=
  (δ K n).inv ≫ F.rightDerivedFunctorPlusTruncGEHomologyInfinityFactor K b n ≫
    (δ ((t.truncGE n).obj K) n).hom

/-- The literal total lower-projection cohomology map equals the infinity factor. -/
theorem canonicalTotalTruncGEHomologyMap_eq_infinityFactor
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    F.canonicalTotalTruncGEHomologyMap K n =
      F.canonicalTotalTruncGEHomologyInfinityFactor K b n := by
  rw [canonicalTotalTruncGEHomologyMap_transport,
    rightDerivedFunctorPlusVerticalTruncation_app,
    F.rightDerivedFunctorPlusTruncGEHomologyMap_eq_infinityFactor K b n]
  rfl

/-- The original actual-unit-normalized axis and single map are the full lower target factor. -/
theorem canonicalTotalTruncGEHomologyInfinityFactor_eq_axisUnit
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    F.canonicalTotalTruncGEHomologyInfinityFactor K b n =
      F.canonicalTotalVerticalInfinityEdge K b n ≫
        (F.canonicalTotalSingleHomologyIsoSelf n ((HC n).obj K)).inv ≫
        (F.canonicalTotalSingleToTruncGEHomologyIso n K).hom := by
  simp only [canonicalTotalTruncGEHomologyInfinityFactor,
    rightDerivedFunctorPlusTruncGEHomologyInfinityFactor, canonicalTotalVerticalInfinityEdge,
    canonicalTotalSingleHomologyIsoSelf, canonicalTotalSingleToTruncGEHomologyIso,
    Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The singleton unit and single-to-truncation map transport together. -/
@[reassoc]
theorem canonicalTotalSingleUnit_comp_singleToTruncGE_transport
    (n : ℤ) (K : DerivedCategory.Plus C) :
    F.canonicalTotalSingleUnit n ((HC n).obj K) ≫
        (F.canonicalTotalSingleToTruncGEHomologyIso n K).hom =
      (F.rightDerivedFunctorPlusSingleUnit n).app ((HC n).obj K) ≫
        (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom ≫
        (δ ((t.truncGE n).obj K) n).hom := by
  simp only [canonicalTotalSingleUnit, canonicalTotalSingleToTruncGEHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- The full infinity edge retains input and cohomology-sheaf naturality. -/
@[reassoc]
theorem canonicalTotalVerticalInfinityEdge_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b n : ℤ) [K.IsGE b] [L.IsGE b] :
    (HT n).map (R.map f) ≫ F.canonicalTotalVerticalInfinityEdge L b n =
      F.canonicalTotalVerticalInfinityEdge K b n ≫ F.map ((HC n).map f) := by
  rw [F.canonicalTotalCohomologyMap_transport]
  simp only [canonicalTotalVerticalInfinityEdge, Category.assoc, Iso.hom_inv_id_assoc]
  have h := F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_naturality f b n
  simpa only [Category.assoc] using congrArg (fun a ↦ (δ K n).inv ≫ a) h

/-- The full infinity edge is independent of the chosen true lower bound. -/
theorem canonicalTotalVerticalInfinityEdge_lowerBound_independent
    (K : DerivedCategory.Plus C) (b c n : ℤ) [K.IsGE b] [K.IsGE c] :
    F.canonicalTotalVerticalInfinityEdge K b n = F.canonicalTotalVerticalInfinityEdge K c n := by
  rw [canonicalTotalVerticalInfinityEdge, canonicalTotalVerticalInfinityEdge,
    F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_lowerBound_independent K b c n]

end Vertical

end CategoryTheory.Functor
