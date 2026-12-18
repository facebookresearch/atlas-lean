/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeCochainLimit
public import MathlibExt.Algebra.Homology.SequentialMilnor
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# The native integer Milnor sequence of the cofree cochain model

Native zero extension places the cofree two-term cochain tower at integer degrees zero and one.
Its degree-zero homology tower is the original sequence, and its other stage homology vanishes.
Its successor maps retain degreewise sections. With exact countable products, the Milnor sequence
computes first homology of the integer tower limit as original sequential lim-one. Its projection
formula retains the actual native Milnor connecting map. No equality with a differently presented
limit connecting map is supplied as a premise or asserted without proof.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped ZeroObject

universe u v

namespace CategoryTheory.Limits.SequentialCofree

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- Native zero extension of the actual cofree stage tower to integer cochain degrees. -/
abbrev integerTower (X : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  tower C X ⋙ ComplexShape.embeddingUpNat.extendFunctor C

/-- Native extension homology identifies every nonnegative integer stage degree with its original
nonnegative cochain degree. -/
def integerStageHomologyIso (X : ℕᵒᵖ ⥤ C) (n k : ℕ) :
    ((integerTower C X).obj (op n)).homology (k : ℤ) ≅ (stage C X n).homology k :=
  (stage C X n).extendHomologyIso ComplexShape.embeddingUpNat rfl

/-- The integer zero-degree homology tower retains the original sequence and its original maps.
-/
def integerStageHomologyZeroNatIso (X : ℕᵒᵖ ⥤ C) :
    integerTower C X ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0 ≅ X :=
  NatIso.ofComponents
    (fun t => (stage C X t.unop).extendHomologyIso ComplexShape.embeddingUpNat
      (j := 0) (j' := 0) rfl ≪≫ stageHomologyZeroIso C X t.unop)
    (fun f => by
      simp only [Iso.trans_hom, Category.assoc,
        HomologicalComplex.extendHomologyIso_hom_naturality_assoc,
        stageHomologyZeroIso_naturality])

/-- Integer degree one has zero stage homology by native extension of the earned stage result.
-/
theorem isZero_integerStageHomology_one (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    IsZero (((integerTower C X).obj (op n)).homology 1) :=
  IsZero.of_iso (isZero_stageHomology_one C X n) (integerStageHomologyIso C X n 1)

/-- Every integer stage degree at least two has zero homology. -/
theorem isZero_integerStageHomology_add_two (X : ℕᵒᵖ ⥤ C) (n k : ℕ) :
    IsZero (((integerTower C X).obj (op n)).homology ((k + 2 : ℕ) : ℤ)) :=
  IsZero.of_iso (isZero_stageHomology_add_two C X n k)
    (integerStageHomologyIso C X n (k + 2))

/-- Native zero extension gives zero objects in every negative integer cochain degree. -/
theorem isZero_integerStage_obj_neg (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : ℤ) (hi : i < 0) :
    IsZero (((integerTower C X).obj (op n)).X i) := by
  apply (stage C X n).isZero_extend_X ComplexShape.embeddingUpNat i
  intro k
  change (k : ℤ) ≠ i
  exact ne_of_gt (lt_of_lt_of_le hi (Int.natCast_nonneg k))

/-- Negative integer stage homology is zero, independently of the original sequence objects. -/
theorem isZero_integerStageHomology_neg (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : ℤ) (hi : i < 0) :
    IsZero (((integerTower C X).obj (op n)).homology i) :=
  (HomologicalComplex.ExactAt.of_isZero (isZero_integerStage_obj_neg C X n i hi)).isZero_homology

/-- The native degreewise stage sections transport through the actual extension object charts.
-/
def integerTransitionSplitEpi (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : ℤ) :
    SplitEpi (((integerTower C X).map (homOfLE (Nat.le_succ n)).op).f i) := by
  by_cases hi : 0 ≤ i
  · let k := i.toNat
    have hk : ComplexShape.embeddingUpNat.f k = i := by
      change (i.toNat : ℤ) = i
      exact Int.toNat_of_nonneg hi
    let eS := (stage C X (n + 1)).extendXIso ComplexShape.embeddingUpNat hk
    let eT := (stage C X n).extendXIso ComplexShape.embeddingUpNat hk
    let s := stageTransitionSplitEpi C X n k
    refine ⟨eT.hom ≫ s.section_ ≫ eS.inv, ?_⟩
    change (eT.hom ≫ s.section_ ≫ eS.inv) ≫
      (HomologicalComplex.extendMap ((tower C X).map (homOfLE (Nat.le_succ n)).op)
        ComplexShape.embeddingUpNat).f i = 𝟙 _
    rw [HomologicalComplex.extendMap_f _ _ hk]
    calc
      _ = eT.hom ≫ (s.section_ ≫ ((tower C X).map
          (homOfLE (Nat.le_succ n)).op).f k) ≫ eT.inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eT.hom ≫ 𝟙 _ ≫ eT.inv := by rw [s.id]
      _ = _ := by rw [Category.id_comp, Iso.hom_inv_id]
  · exact ⟨0, (isZero_integerStage_obj_neg C X n i (lt_of_not_ge hi)).eq_of_src _ _⟩

/-- The actual integer stage sections used by the native cochain Roos exact sequence. -/
def integerSections (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : ℤ) :
    ((integerTower C X).obj (op n)).X i ⟶ ((integerTower C X).obj (op (n + 1))).X i :=
  (integerTransitionSplitEpi C X n i).section_

/-- Every supplied integer section is a genuine right inverse of the original truncation map.
-/
theorem integerSections_id (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : ℤ) :
    integerSections C X n i ≫ ((integerTower C X).map
      (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ :=
  (integerTransitionSplitEpi C X n i).id

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos

/-- The actual integer cofree tower has the native Roos short exact sequence, earned from its
degreewise truncation sections. -/
def integerRoosShortExact (X : ℕᵒᵖ ⥤ C) :
    (sequentialLimitShortComplex (integerTower C X)).ShortExact :=
  HomologicalComplex.sequentialComplexRoosShortExact (integerTower C X)
    (integerSections C X) (integerSections_id C X)

/-- Native extension of the original degreewise limit cone to the integer cofree tower. -/
def integerLimitCone (X : ℕᵒᵖ ⥤ C) : Cone (integerTower C X) :=
  (ComplexShape.embeddingUpNat.extendFunctor C).mapCone (limitCone C X)

/-- The extended cone is limiting: nonnegative evaluation is the original evaluation, and all
negative objects are genuinely zero. No preservation-of-limits hypothesis is supplied. -/
def integerLimitConeIsLimit (X : ℕᵒᵖ ⥤ C) : IsLimit (integerLimitCone C X) := by
  apply HomologicalComplex.isLimitOfEval (integerTower C X)
  intro i
  by_cases hi : 0 ≤ i
  · have hk : ComplexShape.embeddingUpNat.f i.toNat = i := by
      change (i.toNat : ℤ) = i
      exact Int.toNat_of_nonneg hi
    let E := ComplexShape.embeddingUpNat.extendFunctor C
    let V := HomologicalComplex.eval C (ComplexShape.up ℤ) i
    haveI : PreservesLimit (tower C X) (E ⋙ V) :=
      preservesLimit_of_natIso (tower C X)
        (ComplexShape.Embedding.extendFunctorCompEvalIso
          (C := C) (e := ComplexShape.embeddingUpNat) hk).symm
    exact IsLimit.ofIsoLimit (isLimitOfPreserves (E ⋙ V) (limitConeIsLimit C X))
      (Functor.mapConeMapCone (H := E) (H' := V) (limitCone C X)).symm
  · have hz : IsZero (((limitComplex C X).extend ComplexShape.embeddingUpNat).X i) := by
      apply (limitComplex C X).isZero_extend_X ComplexShape.embeddingUpNat i
      intro k
      change (k : ℤ) ≠ i
      exact ne_of_gt (lt_of_lt_of_le (lt_of_not_ge hi) (Int.natCast_nonneg k))
    exact
      { lift := fun _ => 0
        fac := fun t j =>
          (isZero_integerStage_obj_neg C X j.unop i (lt_of_not_ge hi)).eq_of_tgt _ _
        uniq := fun _ _ _ => hz.eq_of_tgt _ _ }

/-- The actual integer tower limit is the native zero extension of the original Roos complex.
-/
def integerLimitIsoRoos (X : ℕᵒᵖ ⥤ C) :
    limit (integerTower C X) ≅ (roosComplex C X).extend ComplexShape.embeddingUpNat :=
  limit.isoLimitCone ⟨integerLimitCone C X, integerLimitConeIsLimit C X⟩ ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor C).mapIso (limitComplexIsoRoos C X)

/-- The integer cofree limit has original inverse limit as degree-zero homology. -/
def integerLimitHomologyZeroIso (X : ℕᵒᵖ ⥤ C) :
    (limit (integerTower C X)).homology 0 ≅ limit X :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).mapIso
      (integerLimitIsoRoos C X) ≪≫
    (roosComplex C X).extendHomologyIso ComplexShape.embeddingUpNat
      (j := 0) (j' := 0) rfl ≪≫ roosHomologyZeroIso C X

/-- The integer cofree limit has original sequential lim-one as degree-one homology, independently
of exact countable products. -/
def integerLimitHomologyOneIso (X : ℕᵒᵖ ⥤ C) :
    (limit (integerTower C X)).homology 1 ≅ sequentialLimOne X :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 1).mapIso
      (integerLimitIsoRoos C X) ≪≫
    (roosComplex C X).extendHomologyIso ComplexShape.embeddingUpNat
      (j := 1) (j' := 1) rfl ≪≫ roosHomologyOneIso C X

/-- Integer limit homology in all degrees at least two is zero. -/
theorem isZero_integerLimitHomology_add_two (X : ℕᵒᵖ ⥤ C) (k : ℕ) :
    IsZero ((limit (integerTower C X)).homology ((k + 2 : ℕ) : ℤ)) :=
  IsZero.of_iso (isZero_roosHomology_add_two C X k)
    ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) ((k + 2 : ℕ) : ℤ)).mapIso
        (integerLimitIsoRoos C X) ≪≫
      (roosComplex C X).extendHomologyIso ComplexShape.embeddingUpNat
        (j := k + 2) (j' := ((k + 2 : ℕ) : ℤ)) rfl)

/-- Negative integer limit homology is zero because every negative Roos object is zero. -/
theorem isZero_integerLimitHomology_neg (X : ℕᵒᵖ ⥤ C) (i : ℤ) (hi : i < 0) :
    IsZero ((limit (integerTower C X)).homology i) := by
  have hz : IsZero (((roosComplex C X).extend ComplexShape.embeddingUpNat).X i) := by
    apply (roosComplex C X).isZero_extend_X ComplexShape.embeddingUpNat i
    intro k
    change (k : ℤ) ≠ i
    exact ne_of_gt (lt_of_lt_of_le hi (Int.natCast_nonneg k))
  exact IsZero.of_iso (HomologicalComplex.ExactAt.of_isZero hz).isZero_homology
    ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).mapIso
      (integerLimitIsoRoos C X))

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

/-- The original integer Milnor short complex of the actual cofree model, with its native maps.
-/
abbrev integerMilnorShortComplex (X : ℕᵒᵖ ⥤ C) (n : ℤ) : ShortComplex C :=
  HomologicalComplex.sequentialMilnorShortComplex (integerTower C X)
    (integerSections C X) (integerSections_id C X) n

/-- The actual native Milnor short complex is short exact under exact countable products. -/
theorem integerMilnorShortComplex_shortExact (X : ℕᵒᵖ ⥤ C) (n : ℤ) :
    (integerMilnorShortComplex C X n).ShortExact :=
  HomologicalComplex.sequentialMilnorShortComplex_shortExact (integerTower C X)
    (integerSections C X) (integerSections_id C X) n

/-- The limit of the degree-one integer stage homology tower is zero by its actual projections.
-/
theorem isZero_limit_integerStageHomology_one (X : ℕᵒᵖ ⥤ C) :
    IsZero (limit (integerTower C X ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 1)) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply limit.hom_ext
  intro t
  rw [Category.id_comp, zero_comp]
  exact (isZero_integerStageHomology_one C X t.unop).eq_of_tgt _ _

/-- The actual Milnor injection is invertible in degree one; its source is transported through
the original degree-zero stage homology tower, yielding original sequential lim-one. -/
def integerMilnorHomologyOneIso (X : ℕᵒᵖ ⥤ C) :
    (limit (integerTower C X)).homology 1 ≅ sequentialLimOne X := by
  let S := integerMilnorShortComplex C X 1
  have hS := integerMilnorShortComplex_shortExact C X 1
  haveI : Mono S.f := hS.mono_f
  haveI : Epi S.f :=
    (ShortComplex.exact_iff_epi S
      ((isZero_limit_integerStageHomology_one C X).eq_zero_of_tgt S.g)).1
      hS.exact
  haveI : IsIso S.f := isIso_of_mono_of_epi S.f
  exact (asIso S.f).symm ≪≫
    (sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C).mapIso (integerStageHomologyZeroNatIso C X)

/-- The inverse Milnor comparison retains the actual first map of the native Milnor sequence.
-/
@[reassoc]
theorem integerMilnorHomologyOneIso_first_map (X : ℕᵒᵖ ⥤ C) :
    ((sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C).mapIso
      (integerStageHomologyZeroNatIso C X)).hom ≫ (integerMilnorHomologyOneIso C X).inv =
        (integerMilnorShortComplex C X 1).f := by
  change ((sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C).mapIso
      (integerStageHomologyZeroNatIso C X)).hom ≫
    (((sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C).mapIso
      (integerStageHomologyZeroNatIso C X)).inv ≫
        (integerMilnorShortComplex C X 1).f) = _
  exact Iso.hom_inv_id_assoc _ _

/-- The original stage-homology product quotient reads the actual native Milnor connecting map
under the comparison, without replacing that connecting map by an assumed class formula. -/
@[reassoc]
theorem integerMilnorHomologyOneIso_native_π (X : ℕᵒᵖ ⥤ C) :
    sequentialLimOneπ (integerTower C X ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0) ≫
        ((sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C).mapIso
          (integerStageHomologyZeroNatIso C X)).hom ≫
            (integerMilnorHomologyOneIso C X).inv =
      (HomologicalComplex.sequentialProductHomologyIso (integerTower C X) 0).inv ≫
        (integerRoosShortExact C X).δ 0 1 (ComplexShape.up_mk 0 1 rfl) := by
  rw [integerMilnorHomologyOneIso_first_map]
  exact HomologicalComplex.sequentialMilnorShortComplex_π_f (integerTower C X)
    (integerSections C X) (integerSections_id C X) 1

end ExactProducts

end CategoryTheory.Limits.SequentialCofree
