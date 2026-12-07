/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.ConvergenceEdges

/-!
# Smart truncation maps and the infinity terms of a right-derived spectral sequence

The horizontal map is the image of `τ≤0 K ⟶ K` under derived cohomology.
Its source comparison is the canonical degree-zero singleton comparison.
For connective inputs, the map factors through the horizontal page-two
quotient and the associated graded of the same truncation spectral sequence.

The vertical formulas apply to every bounded-below input and every integer
cohomological degree. The map induced by `K ⟶ τ≥n K` factors through the
zeroth projection of the native inverse-page tower. Its normalization uses
the actual derived-unit comparison for the single cohomology object and the
inverse of its single-to-truncation cohomology isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

section Horizontal

/-- The inverse horizontal source comparison is induced by the inverse
`H⁰(K)[0] ≅ τ≤0 K`, followed by the ordinary right-derived singleton comparison. -/
theorem rightDerivedFunctorPlusHorizontalStepIso_inv
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerivedFunctorPlusHorizontalStepIso n K).inv =
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.singleH0TruncLEIso K).inv) ≫
        (F.rightDerivedFunctorPlusSingleIso n).hom.app
          ((DerivedCategory.Plus.homologyFunctor C 0).obj K) := by
  simp only [rightDerivedFunctorPlusHorizontalStepIso, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_inv]

/-- The horizontal infinity factor with source the derived cohomology of
the actual upper truncation, before its ordinary-derived source normalization. -/
def rightDerivedFunctorPlusTruncLEHomologyInfinityFactor
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.TStructure.t.truncLE 0).obj K)) ⟶
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj (F.rightDerivedFunctorPlus.obj K) :=
  (F.rightDerivedFunctorPlusHorizontalStepIso n K).inv ≫
    (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv ≫
      F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 n 0).hom ≫
          F.rightDerivedFunctorPlusHorizontalGradedToTotal n K

/-- Applying derived cohomology to `τ≤0 K ⟶ K` gives the horizontal infinity factor. -/
theorem rightDerivedFunctorPlusTruncLEHomologyMap_eq_infinityFactor
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K)) =
      F.rightDerivedFunctorPlusTruncLEHomologyInfinityFactor n K := by
  calc
    _ = (F.rightDerivedFunctorPlusHorizontalStepIso n K).inv ≫
        F.rightDerivedFunctorPlusHorizontalEdge n K := by
      rw [F.rightDerivedFunctorPlusHorizontalEdge_eq_step n K]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact (F.rightDerivedFunctorPlusSpectralObject_stepToAbutment K n 1).symm
    _ = _ := by
      rw [F.rightDerivedFunctorPlusHorizontalEdge_eq_infinityFactor K n]
      rfl

/-- The horizontal infinity factor commutes with the actual upper-truncation
map of every morphism between connective inputs. -/
@[reassoc]
theorem rightDerivedFunctorPlusTruncLEHomologyInfinityFactor_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncLE 0).map f)) ≫
        F.rightDerivedFunctorPlusTruncLEHomologyInfinityFactor n L =
      F.rightDerivedFunctorPlusTruncLEHomologyInfinityFactor n K ≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map (F.rightDerivedFunctorPlus.map f) := by
  rw [← F.rightDerivedFunctorPlusTruncLEHomologyMap_eq_infinityFactor n L,
    ← F.rightDerivedFunctorPlusTruncLEHomologyMap_eq_infinityFactor n K]
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  change P.map ((DerivedCategory.Plus.TStructure.t.truncLE 0).map f) ≫
      P.map ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app L) =
    P.map ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K) ≫ P.map f
  rw [← P.map_comp, ← P.map_comp,
    (DerivedCategory.Plus.TStructure.t.truncLEι 0).naturality f]

/-- The ordinary-derived horizontal edge uses the canonical singleton, then
the image of the actual upper-truncation inclusion, and the same infinity factor. -/
theorem rightDerivedFunctorPlusHorizontalTruncation_eq_infinityFactor
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerivedFunctorPlusSingleIso n).inv.app
        ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≫
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.singleH0TruncLEIso K).hom) ≫
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.TStructure.t.truncLEι 0).app K)) =
      (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv ≫
        F.rightDerivedFunctorPlusHorizontalPageTwoToInfinity K n ≫
          (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 n 0).hom ≫
            F.rightDerivedFunctorPlusHorizontalGradedToTotal n K := by
  calc
    _ = F.rightDerivedFunctorPlusHorizontalEdge n K := by
      simp only [rightDerivedFunctorPlusHorizontalEdge, DerivedCategory.Plus.singleH0Inclusion,
        F.rightDerivedFunctorPlus.map_comp,
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map_comp, Category.assoc]
    _ = _ := F.rightDerivedFunctorPlusHorizontalEdge_eq_infinityFactor K n

end Horizontal

section Vertical

variable [PreservesFiniteLimits F]

/-- The length-one interval presentation of the vertical page-two object in
an arbitrary integer degree, with `0 + n` identified with `n`. -/
def rightDerivedFunctorPlusVerticalIntegerPageIso
    (K : DerivedCategory.Plus C) (n : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2 le_rfl).X (0, n) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.TStructure.t.truncGELT n (n + 1)).obj K)) := by
  simpa only [zero_add] using F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K 0 n

/-- The integer-degree vertical interval presentation preserves the same native page map. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalIntegerPageIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, n) ≫
        (F.rightDerivedFunctorPlusVerticalIntegerPageIso L n).hom =
      (F.rightDerivedFunctorPlusVerticalIntegerPageIso K n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.TStructure.t.truncGELT n (n + 1)).map f)) := by
  simpa only [rightDerivedFunctorPlusVerticalIntegerPageIso, zero_add] using
    F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso_naturality f 0 n

/-- The vertical page-two axis identified with `F(Hⁿ K)` through the
canonical length-one interval and the actual derived-unit single-object comparison. -/
def rightDerivedFunctorPlusVerticalIntegerAxisIso
    (K : DerivedCategory.Plus C) (n : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2 le_rfl).X (0, n) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) :=
  F.rightDerivedFunctorPlusVerticalIntegerPageIso K n ≪≫
    (F.rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso n).app K

/-- The integer-degree vertical axis uses the canonical singleton map and
the derived-unit normalization on its actual forward morphism. -/
theorem rightDerivedFunctorPlusVerticalIntegerAxisIso_hom
    (K : DerivedCategory.Plus C) (n : ℤ) :
    (F.rightDerivedFunctorPlusVerticalIntegerAxisIso K n).hom =
      (F.rightDerivedFunctorPlusVerticalIntegerPageIso K n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor n).hom.app K) ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app
          ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  simp [rightDerivedFunctorPlusVerticalIntegerAxisIso,
    rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso, Category.assoc]

/-- The actual vertical axis comparison is natural in every bounded-below input map. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalIntegerAxisIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, n) ≫
        (F.rightDerivedFunctorPlusVerticalIntegerAxisIso L n).hom =
      (F.rightDerivedFunctorPlusVerticalIntegerAxisIso K n).hom ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  dsimp only [rightDerivedFunctorPlusVerticalIntegerAxisIso, Iso.trans_hom]
  rw [← Category.assoc, F.rightDerivedFunctorPlusVerticalIntegerPageIso_naturality f n,
    Category.assoc, (F.rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso n).hom.naturality f,
    ← Category.assoc]

/-- Undoing the vertical single-object normalization and then applying the
single-to-truncation comparison gives the actual truncated upper inclusion. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalIntegerAxisIso_comp_singleToTruncGE
    (K : DerivedCategory.Plus C) (n : ℤ) :
    (F.rightDerivedFunctorPlusVerticalIntegerAxisIso K n).hom ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).inv.app
          ((DerivedCategory.Plus.homologyFunctor C n).obj K) ≫
        (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom =
      (F.rightDerivedFunctorPlusVerticalIntegerPageIso K n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.TStructure.t.truncGE n).map
              ((DerivedCategory.Plus.TStructure.t.truncLTι (n + 1)).app K))) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  let s := (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor n).app K
  rw [F.rightDerivedFunctorPlusVerticalIntegerAxisIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_hom,
    DerivedCategory.Plus.homologyToTruncGE_app]
  change (F.rightDerivedFunctorPlusVerticalIntegerPageIso K n).hom ≫
      P.map s.hom ≫ P.map (s.inv ≫
        (DerivedCategory.Plus.TStructure.t.truncGE n).map
          ((DerivedCategory.Plus.TStructure.t.truncLTι (n + 1)).app K)) = _
  rw [← P.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The upper-truncation inclusion surjects on degree-`n` derived cohomology.
Its image is the zeroth restriction-kernel filtration step, which is the whole total object. -/
instance rightDerivedFunctorPlusUpperTruncationHomology_epi
    (K : DerivedCategory.Plus C) (n : ℤ) :
    Epi ((DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.TStructure.t.truncLTι (n + 1)).app K))) := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  let c : EInt := ((n + 1 : ℤ) : EInt)
  haveI : IsIso (Y.stableIntervalKernelFiltration n c).arrow := by
    simpa only [rightDerivedFunctorPlusFiltration, sub_zero] using
      (inferInstance : IsIso (F.rightDerivedFunctorPlusFiltration K n 0).arrow)
  haveI : Epi (Y.stableIntervalStepToImage n c) := by
    dsimp only [stableIntervalStepToImage]
    infer_instance
  have hfac : Y.stableIntervalStepToImage n c ≫
      (Y.stableIntervalImageKernelIso n c).hom ≫
      (Y.stableIntervalKernelFiltration n c).arrow =
      Y.stableIntervalStepToAbutment n c := by
    rw [Category.assoc, Y.stableIntervalImageKernelIso_hom_arrow]
    exact Limits.image.fac _
  rw [← F.rightDerivedFunctorPlusSpectralObject_stepToAbutment K n (n + 1), ← hfac]
  infer_instance

/-- The initial interval class, after the actual vertical axis comparison,
is the upper-truncation inclusion followed by the original vertical truncation edge. -/
@[reassoc]
theorem rightDerivedFunctorPlusStepClassToPage_verticalInteger
    (K : DerivedCategory.Plus C) (n : ℤ) :
    F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl 0 n ≫
        (F.rightDerivedFunctorPlusVerticalIntegerAxisIso K n).hom =
      (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStepToAbutment n
        ((n + 1 : ℤ) : EInt) ≫ F.rightDerivedFunctorPlusVerticalEdge n K := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let e := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K
  let s := (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).app
    ((DerivedCategory.Plus.homologyFunctor C n).obj K)
  apply (cancel_mono (s.inv ≫ e.hom)).1
  rw [Category.assoc, F.rightDerivedFunctorPlusVerticalIntegerAxisIso_comp_singleToTruncGE]
  have hpage : F.rightDerivedFunctorPlusStepClassToPage K 2 le_rfl 0 n ≫
      (F.rightDerivedFunctorPlusVerticalIntegerPageIso K n).hom =
      P.map ((t.truncGEπ n).app ((t.truncLT (n + 1)).obj K)) := by
    simpa only [rightDerivedFunctorPlusVerticalIntegerPageIso, zero_add] using
      F.rightDerivedFunctorPlusStepClassToPage_two_hom_rf K 0 n
  rw [← Category.assoc, hpage,
    F.rightDerivedFunctorPlusSpectralObject_stepToAbutment K n (n + 1),
    F.rightDerivedFunctorPlusVerticalEdge_eq]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_assoc]
  change P.map ((t.truncGEπ n).app ((t.truncLT (n + 1)).obj K)) ≫
      P.map ((t.truncGE n).map ((t.truncLTι (n + 1)).app K)) =
    P.map ((t.truncLTι (n + 1)).app K) ≫ P.map ((t.truncGEπ n).app K)
  rw [← P.map_comp, ← P.map_comp]
  exact P.congr_map ((t.truncGEπ n).naturality ((t.truncLTι (n + 1)).app K)).symm

/-- The integer-degree vertical infinity edge: quotient by `F¹`, the
inverse infinity-to-graded comparison, the literal zeroth tower projection, and the vertical axis. -/
def rightDerivedFunctorPlusVerticalIntegerInfinityEdge
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b 0 n
  exact F.rightDerivedFunctorPlusVerticalTotalToGraded n K ≫
    (F.rightDerivedFunctorPlusPageInfinityGradedIso K b 0 n).inv ≫
      limit.π (F.rightDerivedFunctorPlusPageTower K 0 n) (Opposite.op 0) ≫
        (F.rightDerivedFunctorPlusVerticalIntegerAxisIso K n).hom

/-- For any lower bound, the same infinity projection is the original
unit-normalized vertical truncation edge in every integer degree. -/
theorem rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge K b n =
      F.rightDerivedFunctorPlusVerticalEdge n K := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b 0 n
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  let u := Y.stableIntervalStepToAbutment n ((n + 1 : ℤ) : EInt)
  haveI : Epi u := by
    rw [F.rightDerivedFunctorPlusSpectralObject_stepToAbutment K n (n + 1)]
    infer_instance
  apply (cancel_epi u).1
  dsimp only [rightDerivedFunctorPlusVerticalIntegerInfinityEdge]
  rw [← Category.assoc, ← F.rightDerivedFunctorPlusStepClassToGraded_vertical K n,
    ← F.rightDerivedFunctorPlusStepClassToInfinity_graded K b 0 n]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, F.rightDerivedFunctorPlusStepClassToInfinity_π K b 0 n 0]
  simpa only [rightDerivedFunctorPlusPageTowerStart, max_eq_left (by decide : (1 : ℤ) ≤ 2),
    Nat.cast_zero, add_zero] using
    F.rightDerivedFunctorPlusStepClassToPage_verticalInteger K n

/-- The integer-degree infinity edge is natural for every map on a common
lower-bound domain, using the original right-derived and cohomology-sheaf maps. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalIntegerInfinityEdge_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b n : ℤ) [K.IsGE b] [L.IsGE b] :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge L b n =
      F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge K b n ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  rw [F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge L b n,
    F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge K b n]
  exact F.rightDerivedFunctorPlusVerticalEdge_naturality n f

/-- The vertical infinity edge does not depend on which lower bound is used
to construct the limit comparison for the same bounded-below input. -/
theorem rightDerivedFunctorPlusVerticalIntegerInfinityEdge_lowerBound_independent
    (K : DerivedCategory.Plus C) (b c n : ℤ) [K.IsGE b] [K.IsGE c] :
    F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge K b n =
      F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge K c n :=
  (F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge K b n).trans
    (F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge K c n).symm

/-- The infinity factor for the actual map to lower-truncation derived cohomology,
with the vertical single-object normalization undone by its actual inverse. -/
def rightDerivedFunctorPlusTruncGEHomologyInfinityFactor
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.TStructure.t.truncGE n).obj K)) :=
  F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge K b n ≫
    (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).inv.app
      ((DerivedCategory.Plus.homologyFunctor C n).obj K) ≫
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom

/-- Applying derived cohomology to the actual `K ⟶ τ≥n K` projection gives
the same infinity factor, with no connectivity requirement on `K`. -/
theorem rightDerivedFunctorPlusTruncGEHomologyMap_eq_infinityFactor
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGEπ n).app K)) =
      F.rightDerivedFunctorPlusTruncGEHomologyInfinityFactor K b n := by
  rw [rightDerivedFunctorPlusTruncGEHomologyInfinityFactor,
    F.rightDerivedFunctorPlusVerticalIntegerInfinityEdge_eq_verticalEdge K b n,
    F.rightDerivedFunctorPlusVerticalEdge_eq]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_assoc,
    F.rightDerivedFunctorPlusVerticalTruncation_app]

/-- The infinity factor of the original lower-truncation projection is
natural for its actual truncated input map. -/
@[reassoc]
theorem rightDerivedFunctorPlusTruncGEHomologyInfinityFactor_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (b n : ℤ) [K.IsGE b] [L.IsGE b] :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusTruncGEHomologyInfinityFactor L b n =
      F.rightDerivedFunctorPlusTruncGEHomologyInfinityFactor K b n ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.TStructure.t.truncGE n).map f)) := by
  rw [← F.rightDerivedFunctorPlusTruncGEHomologyMap_eq_infinityFactor L b n,
    ← F.rightDerivedFunctorPlusTruncGEHomologyMap_eq_infinityFactor K b n]
  exact (F.rightDerivedFunctorPlusVerticalTruncationHomology n n).naturality f

end Vertical

end CategoryTheory.Functor
