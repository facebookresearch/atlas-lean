/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SmartInjectiveTower
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Earned eventual cohomology stabilization of the strict injective model tower

The original smart projection I→τ≥−n I is a quasi-isomorphism in degree q
once −n≤q. Its actual native model unit is a quasi-isomorphism, so the literal
unit into Jₙ is an isomorphism on Hq in this range. Native eventual-constant
limit construction therefore identifies the actual cohomology cone with its
chosen limit.

Before this range the target cohomology is zero. Every actual adjacent
cohomology transition consequently has an earned section, either the inverse
of its proved isomorphism or the zero map into a zero target. The existing
split-difference engine then proves vanishing of the concrete first limit
obstruction, without an assumed cohomology-limit identification.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SmartInjectiveCohomology

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C]

theorem unitStage_quasiIsoAt (I : CochainComplex C ℤ) (n : ℕ) (q : ℤ) (hq : -(n : ℤ) ≤ q) :
    QuasiIsoAt (SmartInjectiveTower.unitStage I n) q := by
  haveI := SmartTruncationTower.projection_quasiIsoAt I n q hq
  dsimp only [SmartInjectiveTower.unitStage]
  infer_instance

theorem unitStage_homology_isIso (I : CochainComplex C ℤ) (n : ℕ) (q : ℤ) (hq : -(n : ℤ) ≤ q) :
    IsIso (homologyMap (SmartInjectiveTower.unitStage I n) q) :=
  (quasiIsoAt_iff_isIso_homologyMap _ q).mp (unitStage_quasiIsoAt I n q hq)

theorem stage_homology_below_isZero (I : CochainComplex C ℤ) (n : ℕ) (q : ℤ) (hq : q < -(n : ℤ)) :
    IsZero (((SmartInjectiveTower.tower I).obj (op n)).homology q) :=
  (Iso.isZero_iff (asIso (homologyMap (SmartInjectiveTower.stages I n).unit.hom q))).mp
    (SmartTruncationTower.cut_homology_below_isZero I n q hq)

def index (q : ℤ) : ℕ := (-q).toNat

theorem index_bound (q : ℤ) : -((index q : ℕ) : ℤ) ≤ q := by dsimp [index]; omega

def homologyCone (I : CochainComplex C ℤ) (q : ℤ) :
    Cone (sequentialHomologyTower (SmartInjectiveTower.tower I) q) :=
  (homologyFunctor C (ComplexShape.up ℤ) q).mapCone (SmartInjectiveTower.cone I)

/-- The actual cohomology tower is natively eventually constant to the proved cut. -/
theorem eventuallyConstantTo (I : CochainComplex C ℤ) (q : ℤ) :
    (sequentialHomologyTower (SmartInjectiveTower.tower I) q).IsEventuallyConstantTo (op (index q)) := by
  intro n a
  have hn : index q ≤ unop n := leOfHom a.unop
  haveI := unitStage_homology_isIso I (unop n) q (by have := index_bound q; omega)
  haveI := unitStage_homology_isIso I (index q) q (index_bound q)
  have he := congrArg (fun f => homologyMap f q) ((SmartInjectiveTower.cone I).w a)
  simp only [homologyMap_comp] at he
  change homologyMap (SmartInjectiveTower.unitStage I (unop n)) q ≫
    homologyMap ((SmartInjectiveTower.tower I).map a) q =
      homologyMap (SmartInjectiveTower.unitStage I (index q)) q at he
  exact IsIso.of_isIso_fac_left he

/-- The native eventual-constant theorem earns the actual cohomology cone limit. -/
def homologyCone_isLimit (I : CochainComplex C ℤ) (q : ℤ) : IsLimit (homologyCone I q) := by
  haveI : IsIso ((homologyCone I q).π.app (op (index q))) :=
    unitStage_homology_isIso I (index q) q (index_bound q)
  exact (eventuallyConstantTo I q).isLimitOfIsIso (homologyCone I q)

theorem homology_bond_isIso (I : CochainComplex C ℤ) (q : ℤ) (n : ℕ) (hq : -(n : ℤ) ≤ q) :
    IsIso (homologyMap ((SmartInjectiveTower.tower I).map (homOfLE (Nat.le_succ n)).op) q) := by
  haveI := unitStage_homology_isIso I n q hq
  haveI := unitStage_homology_isIso I (n + 1) q (by omega)
  have he := congrArg (fun f => homologyMap f q) (SmartInjectiveTower.unitStage_bond I n)
  simp only [homologyMap_comp] at he
  exact IsIso.of_isIso_fac_left he

/-- Actual cohomology transition sections, determined by the two earned ranges. -/
def homologySection (I : CochainComplex C ℤ) (q : ℤ) (n : ℕ) :
    ((SmartInjectiveTower.tower I).obj (op n)).homology q ⟶
      ((SmartInjectiveTower.tower I).obj (op (n + 1))).homology q := by
  exact if hq : -(n : ℤ) ≤ q then by
    haveI := homology_bond_isIso I q n hq
    exact inv (homologyMap ((SmartInjectiveTower.tower I).map (homOfLE (Nat.le_succ n)).op) q)
  else 0

theorem homologySection_id (I : CochainComplex C ℤ) (q : ℤ) (n : ℕ) :
    homologySection I q n ≫
      (sequentialHomologyTower (SmartInjectiveTower.tower I) q).map (homOfLE (Nat.le_succ n)).op = 𝟙 _ := by
  by_cases hq : -(n : ℤ) ≤ q
  · haveI := homology_bond_isIso I q n hq
    simp only [homologySection, dif_pos hq]
    exact IsIso.inv_hom_id _
  · simp only [homologySection, dif_neg hq, CategoryTheory.Limits.zero_comp]
    exact ((stage_homology_below_isZero I n q (by omega)).eq_of_src (𝟙 _) 0).symm

/-- The actual split cohomology transitions earn zero first limit obstruction. -/
theorem limOne_isZero (I : CochainComplex C ℤ) (q : ℤ) :
    IsZero (sequentialLimOne (sequentialHomologyTower (SmartInjectiveTower.tower I) q)) :=
  isZero_sequentialLimOne_of_sections _ (homologySection I q) (homologySection_id I q)

def limitMap (I : CochainComplex C ℤ) (q : ℤ) :
    I.homology q ⟶ limit (sequentialHomologyTower (SmartInjectiveTower.tower I) q) :=
  limit.lift _ (homologyCone I q)

@[reassoc]
theorem limitMap_projection (I : CochainComplex C ℤ) (q : ℤ) (n : ℕ) :
    limitMap I q ≫ limit.π (sequentialHomologyTower (SmartInjectiveTower.tower I) q) (op n) =
      homologyMap (SmartInjectiveTower.unitStage I n) q := limit.lift_π _ _ _

/-- The literal chosen-limit map is an isomorphism by the earned native cone limit. -/
instance limitMap_isIso (I : CochainComplex C ℤ) (q : ℤ) : IsIso (limitMap I q) := by
  let e := IsLimit.conePointUniqueUpToIso (homologyCone_isLimit I q) (limit.isLimit _)
  have he : limitMap I q = e.hom := by
    apply limit.hom_ext
    intro n
    rw [limitMap, limit.lift_π]
    exact (IsLimit.conePointUniqueUpToIso_hom_comp (homologyCone_isLimit I q)
      (limit.isLimit _) n).symm
  rw [he]
  infer_instance

end CochainComplex.SmartInjectiveCohomology
