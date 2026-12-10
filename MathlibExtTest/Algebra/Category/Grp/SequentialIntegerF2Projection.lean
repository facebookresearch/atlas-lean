/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIdempotentMaps
public import MathlibExt.Algebra.Homology.ShortComplex.AbTowerImageStability
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimitExactness
public import MathlibExt.Algebra.Category.Grp.SequentialMittagLeffler
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero integer/F₂ exact-row stabilization and derived-limit client

The middle transition is the actual projection `(z,u) ↦ (z,0)` on
`ℤ × ZMod 2`. Its stable integer image is nonzero, and its F₂ kernel
shows that the transition is not invertible. The generic exact-row API
earns native ML; the existing sequential lim¹ and chosen-limit exact-row
APIs then earn the canonical limit comparison. No ML or desired
comparison is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.SequentialIntegerF2Projection

abbrev L : AddCommGrpCat := AddCommGrpCat.of ℤ
abbrev R : AddCommGrpCat := AddCommGrpCat.of (ZMod 2)
abbrev M : AddCommGrpCat := AddCommGrpCat.of (ℤ × ZMod 2)

def inclusion : L ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun z => (z, 0)
    map_zero' := rfl
    map_add' := by intro x y; simp }

def projection : M ⟶ R := AddCommGrpCat.ofHom (AddMonoidHom.snd ℤ (ZMod 2))
def retraction : M ⟶ L := AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ (ZMod 2))

def rightSection : R ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun u => (0, u)
    map_zero' := rfl
    map_add' := by intro x y; simp }

def row : ShortComplex AddCommGrpCat :=
  ShortComplex.mk inclusion projection (by ext z; rfl)

def rowSplitting : row.Splitting where
  r := retraction
  s := rightSection
  f_r := by ext z; rfl
  s_g := by ext u; rfl
  id := by
    ext x
    rcases x with ⟨z, u⟩
    change (z, 0) + (0, u) = (z, u)
    simp

def transition : row ⟶ row where
  τ₁ := 𝟙 L
  τ₂ := retraction ≫ inclusion
  τ₃ := 0
  comm₁₂ := by ext z; rfl
  comm₂₃ := by ext x; rfl

theorem transition_idempotent : transition ≫ transition = transition := by
  apply ShortComplex.Hom.ext
  · ext z; rfl
  · ext x; rfl
  · ext u; rfl

def rows : ℕᵒᵖ ⥤ ShortComplex AddCommGrpCat :=
  Functor.ofOpSequence (X := fun _ : ℕ => row) (fun _ => transition)

theorem rows_map (i j : ℕ) (hij : i ≤ j) :
    rows.map (homOfLE hij).op = if i = j then 𝟙 row else transition :=
  Functor.ofOpSequence_map_eq_of_idempotent transition transition_idempotent i j hij

def towerRow : ShortComplex (ℕᵒᵖ ⥤ AddCommGrpCat) :=
  (ShortComplex.FunctorEquivalence.inverse (ℕᵒᵖ) AddCommGrpCat).obj rows

def towerRetraction : towerRow.X₂ ⟶ towerRow.X₁ :=
  NatTrans.ofOpSequence (fun _ => retraction) (fun n => by
    change (rows.map (homOfLE (Nat.le_succ n)).op).τ₂ ≫ retraction =
      retraction ≫ (rows.map (homOfLE (Nat.le_succ n)).op).τ₁
    simp only [rows_map, if_neg (show n ≠ n + 1 by omega)]
    ext x
    rfl)

def towerSection : towerRow.X₃ ⟶ towerRow.X₂ :=
  NatTrans.ofOpSequence (fun _ => rightSection) (fun n => by
    change (rows.map (homOfLE (Nat.le_succ n)).op).τ₃ ≫ rightSection =
      rightSection ≫ (rows.map (homOfLE (Nat.le_succ n)).op).τ₂
    simp only [rows_map, if_neg (show n ≠ n + 1 by omega)]
    ext u
    rfl)

def towerSplitting : towerRow.Splitting where
  r := towerRetraction
  s := towerSection
  f_r := by ext j z; rfl
  s_g := by ext j u; rfl
  id := by
    ext j x
    rcases x with ⟨z, u⟩
    change (z, 0) + (0, u) = (z, u)
    simp

theorem towerRow_shortExact : towerRow.ShortExact := towerSplitting.shortExact

theorem middle_isMittagLeffler : towerRow.X₂.IsSequentialMittagLeffler := by
  change (rows ⋙ (ShortComplex.π₂ : ShortComplex AddCommGrpCat ⥤
    AddCommGrpCat)).IsSequentialMittagLeffler
  apply ShortComplex.ab_middle_isSequentialMittagLeffler_of_epi_left_of_eventually_zero_right
    rows (fun _ => rowSplitting.exact)
  · intro i j hij
    rw [rows_map]
    split_ifs <;> change Epi (𝟙 L) <;> infer_instance
  · intro i
    refine ⟨i + 1, Nat.le_succ i, fun j hj => ?_⟩
    rw [rows_map, if_neg (by omega)]
    rfl

theorem left_isMittagLeffler : towerRow.X₁.IsSequentialMittagLeffler := by
  letI (n : ℕ) : Epi (towerRow.X₁.map (homOfLE (Nat.le_succ n)).op) := by
    change Epi ((rows.map (homOfLE (Nat.le_succ n)).op).τ₁)
    rw [rows_map, if_neg (by omega)]
    change Epi (𝟙 L)
    infer_instance
  exact AddCommGrpCat.isMittagLeffler_of_transition_epi _

theorem middle_limOne_isZero : IsZero (sequentialLimOne towerRow.X₂) :=
  AddCommGrpCat.isZero_sequentialLimOne_of_isMittagLeffler _ middle_isMittagLeffler

theorem right_difference_eq_id : sequentialDifference towerRow.X₃ = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  rw [sequentialDifference_π, Category.id_comp]
  change Pi.π _ n - Pi.π _ (n + 1) ≫
    (rows.map (homOfLE (Nat.le_succ n)).op).τ₃ = Pi.π _ n
  rw [rows_map, if_neg (by omega)]
  simp only [transition, comp_zero, sub_zero]

theorem right_limit_isZero : IsZero (limit towerRow.X₃) := by
  have hz : IsZero (kernel (sequentialDifference towerRow.X₃)) := by
    rw [right_difference_eq_id]
    exact isZero_kernel_of_mono _
  exact hz.of_iso (sequentialLimitKernelIso towerRow.X₃)

theorem canonical_limit_comparison_isIso : IsIso (limMap towerRow.f) := by
  have hL := AddCommGrpCat.isZero_sequentialLimOne_of_isMittagLeffler
    towerRow.X₁ left_isMittagLeffler
  have hS := sequentialLimitRow_shortExact_of_isZero towerRow towerRow_shortExact hL
  exact hS.isIso_f_iff.mpr right_limit_isZero

def canonicalLimitIso : limit towerRow.X₁ ≅ limit towerRow.X₂ := by
  letI := canonical_limit_comparison_isIso
  exact asIso (limMap towerRow.f)

theorem canonicalLimitIso_hom : canonicalLimitIso.hom = limMap towerRow.f := rfl

@[reassoc]
theorem canonicalLimitIso_projection (n : ℕ) :
    canonicalLimitIso.hom ≫ limit.π towerRow.X₂ (Opposite.op n) =
      limit.π towerRow.X₁ (Opposite.op n) ≫ inclusion := by
  rw [canonicalLimitIso_hom, limMap_π]
  rfl

theorem middle_transition_not_isIso :
    ¬ IsIso (towerRow.X₂.map (homOfLE (show 0 ≤ 1 by omega)).op) := by
  intro h
  letI := h
  have hi := (AddCommGrpCat.mono_iff_injective
    (towerRow.X₂.map (homOfLE (show 0 ≤ 1 by omega)).op)).1 inferInstance
  have he : ((0 : ℤ), (1 : ZMod 2)) = ((0 : ℤ), (0 : ZMod 2)) := hi (by rfl)
  exact one_ne_zero (congrArg Prod.snd he)

theorem stable_image_eq_integer_image (i j : ℕ) (hij : i < j) :
    Set.range (towerRow.X₂.map (homOfLE hij.le).op) = Set.range inclusion := by
  change Set.range ((rows.map (homOfLE hij.le).op).τ₂) = _
  rw [rows_map, if_neg (by omega)]
  letI : Epi transition.τ₁ := by change Epi (𝟙 L); infer_instance
  exact transition.ab_range_τ₂_eq_range_f_of_epi_left_of_zero_right rowSplitting.exact rfl

theorem stable_image_nonzero (i j : ℕ) (hij : i < j) :
    ((1 : ℤ), (0 : ZMod 2)) ∈
        Set.range (towerRow.X₂.map (homOfLE hij.le).op) ∧
      ((1 : ℤ), (0 : ZMod 2)) ≠ (0 : ℤ × ZMod 2) := by
  constructor
  · refine ⟨((1 : ℤ), (0 : ZMod 2)), ?_⟩
    change (rows.map (homOfLE hij.le).op).τ₂ _ = _
    rw [rows_map, if_neg (by omega)]
    rfl
  · intro h
    exact one_ne_zero (congrArg Prod.fst h)

def integerCone : Cone towerRow.X₂ where
  pt := L
  π := NatTrans.ofOpSequence (fun _ => inclusion) (fun n => by
    change (𝟙 L) ≫ inclusion =
      inclusion ≫ (rows.map (homOfLE (Nat.le_succ n)).op).τ₂
    simp only [rows_map, if_neg (show n ≠ n + 1 by omega)]
    ext z
    rfl)

def integerLimitMap : L ⟶ limit towerRow.X₂ := limit.lift towerRow.X₂ integerCone

@[reassoc]
theorem integerLimitMap_projection (n : ℕ) :
    integerLimitMap ≫ limit.π towerRow.X₂ (Opposite.op n) = inclusion :=
  limit.lift_π integerCone (Opposite.op n)

theorem middle_limit_not_isZero : ¬ IsZero (limit towerRow.X₂) := by
  intro h
  have he : integerLimitMap ≫ limit.π towerRow.X₂ (Opposite.op 0) = 0 := by
    rw [h.eq_of_tgt integerLimitMap 0, zero_comp]
  rw [integerLimitMap_projection] at he
  have h1 := ConcreteCategory.congr_hom he (1 : ℤ)
  exact one_ne_zero (congrArg Prod.fst h1)

def doubleLeft : L ⟶ L := AddCommGrpCat.ofHom
  { toFun := fun z => 2 * z
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add] }

def doubleMiddle : M ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun x => (2 * x.1, x.2)
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add] }

def doubleRow : row ⟶ row where
  τ₁ := doubleLeft
  τ₂ := doubleMiddle
  τ₃ := 𝟙 R
  comm₁₂ := by ext z; rfl
  comm₂₃ := by ext x; rfl

theorem transition_doubleRow_commute : transition ≫ doubleRow = doubleRow ≫ transition := by
  apply ShortComplex.Hom.ext
  · ext z; rfl
  · ext x; rfl
  · ext u; rfl

def doubleRows : rows ⟶ rows :=
  NatTrans.ofOpSequence (fun _ => doubleRow) (fun n => by
    change rows.map (homOfLE (Nat.le_succ n)).op ≫ doubleRow =
      doubleRow ≫ rows.map (homOfLE (Nat.le_succ n)).op
    simp only [rows_map, if_neg (show n ≠ n + 1 by omega)]
    exact transition_doubleRow_commute)

def doubleTowerRow : towerRow ⟶ towerRow :=
  (ShortComplex.FunctorEquivalence.inverse (ℕᵒᵖ) AddCommGrpCat).map doubleRows

/-- The canonical comparison respects the actual noninvertible integer
doubling map and the actual identity on F₂. -/
theorem canonicalLimitIso_naturality :
    limMap doubleTowerRow.τ₁ ≫ canonicalLimitIso.hom =
      canonicalLimitIso.hom ≫ limMap doubleTowerRow.τ₂ := by
  rw [canonicalLimitIso_hom, ← limMap_comp, ← limMap_comp, doubleTowerRow.comm₁₂]

end MathlibExtTest.SequentialIntegerF2Projection
