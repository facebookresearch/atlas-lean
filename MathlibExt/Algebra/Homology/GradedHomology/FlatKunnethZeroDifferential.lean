/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.Monoidal
public import MathlibExt.Algebra.Homology.GradedHomology.ZeroDifferential
public import MathlibExt.Algebra.Homology.TensorComplexExact
public import MathlibExt.Algebra.Homology.HomologicalBicomplex.ZeroOuterRowHomology
public import MathlibExt.Algebra.Homology.HomologicalBicomplex.SignedRowCycleClass
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyComparison

/-!
# Flat zero-differential factors in the canonical Künneth comparison

If the first complex has zero differentials and flat terms, each native
signed row of its tensor bicomplex has the homology of a flat coefficient
tensor. The corrected row coordinates and their finite coproduct cofan
therefore identify the source of the existing canonical tensorator.
The second complex is arbitrary.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex.GradedHomology.FlatKunneth

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "H" => GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

variable (G L : Ch) (hG : HomologicalComplex.ZeroDifferential G)
  (hflat : ∀ p : ℕ, Module.Flat R (G.X p))

/-- The actual native tensor bicomplex used by the canonical chain tensor. -/
abbrev tensorBicomplex := (HomologicalComplex.tensorBicomplexRight L).obj G

/-- Zero differentials of the first complex earn zero outer differentials of its tensor bicomplex. -/
theorem tensorBicomplex_outer_zero (p p' : ℕ) : (tensorBicomplex G L).d p p' = 0 := by
  apply HomologicalComplex.hom_ext
  intro q
  change G.d p p' ▷ L.X q = 0
  rw [hG p p']
  exact zero_whiskerRight _

/-- Flat coefficients and native row coordinates give the actual summand homology comparison. -/
def flatZeroDifferentialRowIso (p q n : ℕ) (h : p + q = n) :
    ((tensorBicomplex G L).totalRow p).homology n ≅ (H.obj G) p ⊗ (H.obj L) q := by
  letI : Module.Flat R (G.X p) := hflat p
  letI : (tensorLeft (G.X p)).PreservesHomology :=
    ModuleCat.universeTensorLeft_preservesHomology (G.X p)
  exact (tensorBicomplex G L).normalizedTotalRowHomologyIso p q n h ≪≫
    (L.sc q).mapHomologyIso (tensorLeft (G.X p)) ≪≫
      ((G.zeroDifferentialHomologyIso p hG).symm ⊗ᵢ Iso.refl _)

/-- The finite row homology family for degree `n` maps into the tensorator's actual source. -/
def flatZeroDifferentialSourceCofan (n : ℕ) :
    Cofan (fun i : Fin (n + 2) => ((tensorBicomplex G L).totalRow i.1).homology n) :=
  Cofan.mk ((H.obj G ⊗ H.obj L) n) (fun i =>
    if hi : i.1 ≤ n then
      (flatZeroDifferentialRowIso G L hG hflat i.1 (n - i.1) n (by omega)).hom ≫
        GradedObject.Monoidal.ιTensorObj (H.obj G) (H.obj L)
          i.1 (n - i.1) n (by omega)
    else 0)

/-- The source cofan has its actual row-coordinate expression on a supported row. -/
theorem flatZeroDifferentialSourceCofan_inj (n : ℕ) (i : Fin (n + 2)) (hi : i.1 ≤ n) :
    (flatZeroDifferentialSourceCofan G L hG hflat n).inj i =
      (flatZeroDifferentialRowIso G L hG hflat i.1 (n - i.1) n (by omega)).hom ≫
        GradedObject.Monoidal.ιTensorObj (H.obj G) (H.obj L)
          i.1 (n - i.1) n (by omega) := by
  simp only [flatZeroDifferentialSourceCofan, dif_pos hi]

/-- The native source cofan is colimit, using the finite diagonal and flat row comparisons. -/
def flatZeroDifferentialSourceCofanIsColimit (n : ℕ) :
    IsColimit (flatZeroDifferentialSourceCofan G L hG hflat n) := by
  refine Cofan.IsColimit.mk _
    (fun s => GradedObject.Monoidal.tensorObjDesc (fun p q h =>
      (flatZeroDifferentialRowIso G L hG hflat p q n h).inv ≫
        s.inj ⟨p, by omega⟩)) ?_ ?_
  · intro s i
    by_cases hi : i.1 ≤ n
    · rw [flatZeroDifferentialSourceCofan_inj G L hG hflat n i hi,
        Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc, Iso.hom_inv_id_assoc]
    · exact ((tensorBicomplex G L).totalRow_homology_isZero_of_lt i.1 n (by omega)).
        eq_of_src _ _
  · intro s m hm
    apply GradedObject.Monoidal.tensorObj_ext
    intro p q h
    let i : Fin (n + 2) := ⟨p, by omega⟩
    have hi : i.1 ≤ n := by dsimp [i]; omega
    have hq : n - i.1 = q := by dsimp [i]; omega
    have hm' := hm i
    rw [flatZeroDifferentialSourceCofan_inj G L hG hflat n i hi] at hm'
    simp only [hq, i] at hm'
    rw [GradedObject.Monoidal.ι_tensorObjDesc]
    apply (cancel_epi (flatZeroDifferentialRowIso G L hG hflat p q n h).hom).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hm'

/-- The actual tensor of the two native cycle inclusions in a fixed bicomplex row. -/
def tensorRowCycle (p q : ℕ) : G.cycles p ⊗ L.cycles q ⟶ ((tensorBicomplex G L).X p).X q :=
  G.iCycles p ⊗ₘ L.iCycles q

/-- That morphism is a cycle for the actual inner coefficient differential. -/
theorem tensorRowCycle_d_zero (p q : ℕ) :
    tensorRowCycle G L p q ≫ ((tensorBicomplex G L).X p).d q
      ((ComplexShape.down ℕ).next q) = 0 := by
  change (G.iCycles p ⊗ₘ L.iCycles q) ≫
    (G.X p ◁ L.d q ((ComplexShape.down ℕ).next q)) = 0
  rw [← id_tensorHom, tensorHom_comp_tensorHom, L.iCycles_d, Category.comp_id]
  simp only [tensorHom_def, zero_whiskerLeft, comp_zero]

/-- The native signed-row homology class represented by a tensor of source cycles. -/
def tensorRowCycleClass (p q n : ℕ) (h : p + q = n) :
    G.cycles p ⊗ L.cycles q ⟶ ((tensorBicomplex G L).totalRow p).homology n :=
  (tensorBicomplex G L).totalRowCycleClass p q n h (tensorRowCycle G L p q)
    (tensorRowCycle_d_zero G L p q)

/-- The earned row comparison carries the actual tensor cycle class to its native quotients. -/
@[reassoc]
theorem tensorRowCycleClass_rowIso (p q n : ℕ) (h : p + q = n) :
    tensorRowCycleClass G L p q n h ≫ (flatZeroDifferentialRowIso G L hG hflat p q n h).hom =
      G.homologyπ p ⊗ₘ L.homologyπ q := by
  let B := tensorBicomplex G L
  let F := tensorLeft (G.X p)
  letI : Module.Flat R (G.X p) := hflat p
  letI : PreservesFiniteLimits F := ModuleCat.universeTensorLeft_preservesFiniteLimits (G.X p)
  letI : F.PreservesHomology := ModuleCat.universeTensorLeft_preservesHomology (G.X p)
  let x := tensorRowCycle G L p q
  let c := (B.X p).liftCycles x ((ComplexShape.down ℕ).next q) rfl
    (tensorRowCycle_d_zero G L p q)
  have hc : c ≫ ((L.sc q).mapCyclesIso F).hom = G.iCycles p ⊗ₘ 𝟙 (L.cycles q) := by
    apply (cancel_mono (F.map (L.iCycles q))).mp
    rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
    change (B.X p).liftCycles x ((ComplexShape.down ℕ).next q) rfl
        (tensorRowCycle_d_zero G L p q) ≫ (B.X p).iCycles q =
      (G.iCycles p ⊗ₘ 𝟙 (L.cycles q)) ≫ (G.X p ◁ L.iCycles q)
    rw [HomologicalComplex.liftCycles_i, ← id_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.id_comp, x, tensorRowCycle]
  have hGπ : G.iCycles p ≫ (G.zeroDifferentialHomologyIso p hG).inv = G.homologyπ p := by
    rw [← HomologicalComplex.ZeroDifferential.projection_homologyIso hG p,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change B.totalRowCycleClass p q n h x (tensorRowCycle_d_zero G L p q) ≫
      (B.normalizedTotalRowHomologyIso p q n h).hom ≫
        ((L.sc q).mapHomologyIso F).hom ≫
          ((G.zeroDifferentialHomologyIso p hG).inv ⊗ₘ 𝟙 (L.homology q)) = _
  rw [B.totalRowCycleClass_normalizedHomologyIso_assoc,
    ShortComplex.mapHomologyIso_homologyπ]
  have hc' := congrArg (fun f => f ≫ F.map (L.homologyπ q) ≫
      ((G.zeroDifferentialHomologyIso p hG).inv ⊗ₘ 𝟙 (L.homology q))) hc
  simp only [Category.assoc] at hc'
  rw [hc']
  change (G.iCycles p ⊗ₘ 𝟙 (L.cycles q)) ≫ (G.X p ◁ L.homologyπ q) ≫
      ((G.zeroDifferentialHomologyIso p hG).inv ⊗ₘ 𝟙 (L.homology q)) = _
  rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp only [Category.comp_id, Category.id_comp, hGπ]

/-- The inverse row comparison is represented by the original tensor cycles. -/
@[reassoc]
theorem rowIso_inv_tensor_quotients (p q n : ℕ) (h : p + q = n) :
    (G.homologyπ p ⊗ₘ L.homologyπ q) ≫
        (flatZeroDifferentialRowIso G L hG hflat p q n h).inv =
      tensorRowCycleClass G L p q n h := by
  apply (cancel_mono (flatZeroDifferentialRowIso G L hG hflat p q n h).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (tensorRowCycleClass_rowIso G L hG hflat p q n h).symm

/-- The actual row cycle class followed by the row inclusion is the canonical total cycle class. -/
@[reassoc]
theorem tensorRowCycleClass_total (p q n : ℕ) (h : p + q = n) :
    tensorRowCycleClass G L p q n h ≫ HomologicalComplex.homologyMap
        ((tensorBicomplex G L).zeroOuterRowInclusion
          (tensorBicomplex_outer_zero G L hG) p) n =
      GradedHomology.cyclesPair G L p q n h ≫ (G ⊗ L).homologyπ n := by
  let B := tensorBicomplex G L
  let i := B.zeroOuterRowInclusion (tensorBicomplex_outer_zero G L hG) p
  let x := tensorRowCycle G L p q
  let c := B.totalRowCycleLift p q n h x (tensorRowCycle_d_zero G L p q)
  have hc : c ≫ HomologicalComplex.cyclesMap i n = GradedHomology.cyclesPair G L p q n h := by
    apply (cancel_mono ((G ⊗ L).iCycles n)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i,
      B.totalRowCycleLift_iCycles_assoc, GradedHomology.cyclesPair_i]
    change x ≫ (B.totalRowXIso p q n h).inv ≫
        HomologicalComplex₂.zeroOuterRowInclusionX B p n =
      (G.iCycles p ⊗ₘ L.iCycles q) ≫ ιTensorObj G L p q n h
    rw [B.zeroOuterRowInclusionX_coordinate]
    rfl
  rw [tensorRowCycleClass, B.totalRowCycleClass_eq, Category.assoc,
    HomologicalComplex.homologyπ_naturality]
  simpa only [c, i, x, Category.assoc] using
    congrArg (fun f => f ≫ (G ⊗ L).homologyπ n) hc

/-- Native row homology coordinates commute with the existing canonical tensorator. -/
theorem rowIso_tensorator (p q n : ℕ) (h : p + q = n) :
    (flatZeroDifferentialRowIso G L hG hflat p q n h).hom ≫
        GradedObject.Monoidal.ιTensorObj (H.obj G) (H.obj L) p q n h ≫
          GradedHomology.tensorator G L n =
      HomologicalComplex.homologyMap
        ((tensorBicomplex G L).zeroOuterRowInclusion
          (tensorBicomplex_outer_zero G L hG) p) n := by
  apply (cancel_epi (flatZeroDifferentialRowIso G L hG hflat p q n h).inv).mp
  simp only [Iso.inv_hom_id_assoc]
  letI : Epi (G.homologyπ p ⊗ₘ L.homologyπ q) := GradedHomology.tensor_epi _ _
  apply (cancel_epi (G.homologyπ p ⊗ₘ L.homologyπ q)).mp
  rw [GradedHomology.quotient_tensorator,
    rowIso_inv_tensor_quotients_assoc G L hG hflat p q n h]
  exact (tensorRowCycleClass_total G L hG p q n h).symm

/-- The source cofan and total homology cofan are compared by the actual tensorator. -/
theorem flatZeroDifferentialSourceCofan_tensorator (n : ℕ) (i : Fin (n + 2)) :
    (flatZeroDifferentialSourceCofan G L hG hflat n).inj i ≫
        GradedHomology.tensorator G L n =
      HomologicalComplex.homologyMap
        ((tensorBicomplex G L).zeroOuterRowInclusion
          (tensorBicomplex_outer_zero G L hG) i.1) n := by
  by_cases hi : i.1 ≤ n
  · rw [flatZeroDifferentialSourceCofan_inj G L hG hflat n i hi, Category.assoc]
    exact rowIso_tensorator G L hG hflat i.1 (n - i.1) n (by omega)
  · exact ((tensorBicomplex G L).totalRow_homology_isZero_of_lt i.1 n (by omega)).
      eq_of_src _ _

/-- Flat zero-differential first factors earn invertibility of each actual tensorator component. -/
theorem tensorator_component_isIso_of_zeroDifferential_flat (n : ℕ) :
    IsIso (GradedHomology.tensorator G L n) := by
  let hSource := flatZeroDifferentialSourceCofanIsColimit G L hG hflat n
  let hTarget := (tensorBicomplex G L).zeroOuterFiniteRowHomologyCofanIsColimit
    (tensorBicomplex_outer_zero G L hG) n
  let e := hSource.coconePointUniqueUpToIso hTarget
  have he : GradedHomology.tensorator G L n = e.hom := by
    apply hSource.hom_ext
    intro ⟨i⟩
    exact (flatZeroDifferentialSourceCofan_tensorator G L hG hflat n i).trans
      (IsColimit.comp_coconePointUniqueUpToIso_hom hSource hTarget ⟨i⟩).symm
  rw [he]
  infer_instance

/-- The actual native tensorator is invertible for a flat zero-differential first factor. -/
theorem tensorator_isIso_of_zeroDifferential_flat : IsIso (GradedHomology.tensorator G L) := by
  letI : ∀ n : ℕ, IsIso (GradedHomology.tensorator G L n) :=
    tensorator_component_isIso_of_zeroDifferential_flat G L hG hflat
  let e : H.obj G ⊗ H.obj L ≅ H.obj (G ⊗ L) :=
    GradedObject.isoMk _ _ (fun n => asIso (GradedHomology.tensorator G L n))
  change IsIso e.hom
  infer_instance

end HomologicalComplex.GradedHomology.FlatKunneth
