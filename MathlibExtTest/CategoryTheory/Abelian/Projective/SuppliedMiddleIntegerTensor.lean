/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedMiddleDelta
public import MathlibExt.Algebra.Homology.ChainComplexAugmentation
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# A supplied integer middle resolution and its nonzero tensor boundary

The original nonsplit row is `Z --3→ Z → Z/3`. The supplied middle has
degree-one term Z, degree-zero term Z², differential `(-1,3)` and
augmentation `(3,1)`. Its projectivity and augmentation quasi-isomorphism
are earned by the generic supplied-middle constructor. Tensoring with Z/3
then sends the original right cycle unit to the left class -1.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta HomologicalComplex
open scoped ZeroObject

namespace SuppliedMiddleIntegerTensor

abbrev C := ModuleCat.{0} ℤ

def Z : C := ModuleCat.of ℤ ℤ
def Z3 : C := ModuleCat.of ℤ (ZMod 3)

def three : Z ⟶ Z := (3 : ℤ) • 𝟙 Z

def reduction : Z ⟶ Z3 := ModuleCat.ofHom
  { toFun := fun x => (x : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro a x; simp [smul_eq_mul, zsmul_eq_mul] }

@[simp] theorem three_apply (x : ℤ) : three x = 3 * x := by
  change (3 : ℤ) • x = 3 * x
  simp [smul_eq_mul]

@[simp] theorem reduction_apply (x : ℤ) : reduction x = (x : ZMod 3) := rfl

theorem three_reduction : three ≫ reduction = 0 := by
  ext x
  change reduction (three x) = 0
  simp only [three_apply, reduction_apply, Int.cast_mul]
  norm_num

instance three_mono : Mono three := by
  apply (ModuleCat.mono_iff_injective three).2
  intro x y h
  have h' : (3 : ℤ) * x = 3 * y := by simpa using h
  omega

instance reduction_epi : Epi reduction := by
  apply (ModuleCat.epi_iff_surjective reduction).2
  intro x
  refine ⟨(x.val : ℤ), ?_⟩
  simpa only [reduction_apply, Int.cast_natCast] using ZMod.natCast_zmod_val x

def ground : ShortComplex C := ShortComplex.mk three reduction three_reduction

theorem ground_exact : ground.Exact := by
  apply (ShortComplex.moduleCat_exact_iff ground).2
  intro x hx
  have hd : (3 : ℤ) ∣ x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 (by simpa [ground] using hx)
  obtain ⟨y, hy⟩ := hd
  refine ⟨y, ?_⟩
  simpa only [ground, three_apply] using hy.symm

theorem ground_shortExact : ground.ShortExact where
  exact := ground_exact
  mono_f := three_mono
  epi_g := reduction_epi

theorem ground_not_split : ¬ Nonempty ground.Splitting := by
  rintro ⟨s⟩
  have h := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) s.f_r
  change s.r (3 : ℤ) = 1 at h
  have hr : s.r (3 : ℤ) = 3 * s.r (1 : ℤ) := by
    simpa only [smul_eq_mul, mul_one] using s.r.hom.map_smul (3 : ℤ) (1 : ℤ)
  omega

def rightObj : ℕ → C
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

def rightD : ∀ i j : ℕ, rightObj i ⟶ rightObj j
  | 1, 0 => three
  | _, _ => 0

def rightComplex : ChainComplex C ℕ where
  X := rightObj
  d := rightD
  shape i j hij := by
    rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
      simp_all [rightD, ComplexShape.down_Rel]
  d_comp_d' i j k _ _ := by
    rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
      rcases k with _ | (_ | k) <;> simp [rightD]

@[simp] theorem rightComplex_d_one_zero : rightComplex.d 1 0 = three := rfl

def rightAugmentation : rightComplex ⟶ (ChainComplex.single₀ C).obj Z3 :=
  (ChainComplex.toSingle₀Equiv rightComplex Z3).symm
    ⟨reduction, by simpa only [rightComplex_d_one_zero] using three_reduction⟩

@[simp] theorem rightAugmentation_f_zero : rightAugmentation.f 0 = reduction := by
  simp only [rightAugmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

theorem rightComplex_exactAt_succ (n : ℕ) : rightComplex.ExactAt (n + 1) := by
  cases n with
  | zero =>
      apply (HomologicalComplex.exactAt_iff' rightComplex 2 1 0 (by simp) (by simp)).2
      change (ShortComplex.mk (0 : (0 : C) ⟶ Z) three (by simp)).Exact
      exact (ShortComplex.exact_iff_mono _ rfl).2 inferInstance
  | succ n =>
      change (rightComplex.sc (n + 2)).Exact
      apply ShortComplex.exact_of_isZero_X₂
      change IsZero (0 : C)
      exact isZero_zero C

def rightResolution : ProjectiveResolution Z3 where
  complex := rightComplex
  projective n := by
    rcases n with _ | (_ | n)
    · change Projective Z; infer_instance
    · change Projective Z; infer_instance
    · exact (isZero_zero C).projective
  π := rightAugmentation
  quasiIso := by
    constructor
    intro n
    cases n with
    | zero =>
        apply (ChainComplex.quasiIsoAt_zero_iff_exact_and_epi_augmentation rightAugmentation).2
        constructor
        · simpa only [rightComplex_d_one_zero, rightAugmentation_f_zero, ground] using ground_exact
        · simpa only [rightAugmentation_f_zero] using reduction_epi
    | succ n =>
        exact (quasiIsoAt_iff_exactAt rightAugmentation (n + 1)
          (rightComplex_exactAt_succ n)).2 (ChainComplex.exactAt_succ_single_obj Z3 n)

def leftResolution : ProjectiveResolution Z := ProjectiveResolution.self Z

def middleObj : ℕ → C
  | 0 => Z ⊞ Z
  | 1 => Z
  | _ + 2 => 0

def middleD : ∀ i j : ℕ, middleObj i ⟶ middleObj j
  | 1, 0 => biprod.lift (-𝟙 Z) three
  | _, _ => 0

def middleComplex : ChainComplex C ℕ where
  X := middleObj
  d := middleD
  shape i j hij := by
    rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
      simp_all [middleD, ComplexShape.down_Rel]
  d_comp_d' i j k _ _ := by
    rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
      rcases k with _ | (_ | k) <;> simp [middleD]

def inclusion : leftResolution.complex ⟶ middleComplex :=
  (ChainComplex.fromSingle₀Equiv middleComplex Z).symm biprod.inl

@[simp] theorem inclusion_f_zero : inclusion.f 0 = biprod.inl := by
  simp only [inclusion, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]

@[simp] theorem inclusion_f_succ (n : ℕ) : inclusion.f (n + 1) = 0 := by
  simp only [inclusion, ChainComplex.fromSingle₀Equiv_symm_apply_f_succ]

def projection : middleComplex ⟶ rightResolution.complex where
  f
    | 0 => biprod.snd
    | 1 => 𝟙 Z
    | _ + 2 => 0
  comm' i j hij := by
    rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
      simp [middleComplex, middleD, rightResolution, rightComplex, rightD]

theorem inclusion_projection : inclusion ≫ projection = 0 := by
  ext n
  cases n <;> simp [projection]

theorem supplied_rows_shortExact (n : ℕ) :
    ((ShortComplex.mk inclusion projection inclusion_projection).map
      (eval C (ComplexShape.down ℕ) n)).ShortExact := by
  rcases n with _ | (_ | n)
  · change (ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ Z) biprod.snd (by simp)).ShortExact
    let s : (ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ Z) biprod.snd (by simp)).Splitting :=
      { r := biprod.fst, s := biprod.inr, id := biprod.total }
    exact s.shortExact
  · change (ShortComplex.mk (0 : (0 : C) ⟶ Z) (𝟙 Z) (by simp)).ShortExact
    let s : (ShortComplex.mk (0 : (0 : C) ⟶ Z) (𝟙 Z) (by simp)).Splitting :=
      { r := 0, s := 𝟙 Z, f_r := by simp, id := by simp }
    exact s.shortExact
  · change (ShortComplex.mk (0 : (0 : C) ⟶ 0) 0 (by simp)).ShortExact
    let s : (ShortComplex.mk (0 : (0 : C) ⟶ 0) 0 (by simp)).Splitting :=
      { r := 0, s := 0, f_r := by simp, s_g := by simp, id := by simp }
    exact s.shortExact

def middleAugmentation : middleComplex ⟶ (ChainComplex.single₀ C).obj Z :=
  (ChainComplex.toSingle₀Equiv middleComplex Z).symm
    ⟨biprod.desc three (𝟙 Z), by simp [middleComplex, middleD]⟩

@[simp] theorem middleAugmentation_f_zero :
    middleAugmentation.f 0 = biprod.desc three (𝟙 Z) := by
  simp only [middleAugmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

theorem middleAugmentation_inr :
    (biprod.inr : Z ⟶ Z ⊞ Z) ≫ middleAugmentation.f 0 = 𝟙 Z := by
  rw [middleAugmentation_f_zero]
  simp

theorem middleAugmentation_f_zero_ne_zero : middleAugmentation.f 0 ≠ 0 := by
  intro h
  have he := congrArg (fun f : Z ⊞ Z ⟶ Z => (biprod.inr : Z ⟶ Z ⊞ Z) ≫ f) h
  rw [middleAugmentation_inr, comp_zero] at he
  have hx := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) he
  change (1 : ℤ) = 0 at hx
  omega

theorem augmentation_left :
    leftResolution.π ≫ (ChainComplex.single₀ C).map ground.f = inclusion ≫ middleAugmentation := by
  ext n
  cases n <;> simp [leftResolution, ground]

theorem augmentation_right :
    middleAugmentation ≫ (ChainComplex.single₀ C).map ground.g =
      projection ≫ rightResolution.π := by
  ext n
  cases n with
  | zero =>
      simp only [comp_f, middleAugmentation_f_zero, ChainComplex.single₀_map_f_zero,
        rightAugmentation_f_zero, rightResolution, projection, ground]
      apply biprod.hom_ext' <;> simp [Category.assoc, three_reduction]
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z3
        (n + 1) (by simp)).eq_of_tgt _ _

def suppliedHorseshoe : ProjectiveResolution.HorseshoeData ground_shortExact
    leftResolution rightResolution :=
  ProjectiveResolution.horseshoeOfDegreewiseShortExact ground ground_shortExact
    leftResolution rightResolution middleComplex inclusion projection inclusion_projection
    supplied_rows_shortExact middleAugmentation augmentation_left augmentation_right

example (n : ℕ) : Projective (middleComplex.X n) := suppliedHorseshoe.middle.projective n

example : QuasiIso middleAugmentation := suppliedHorseshoe.middle.quasiIso

example : IsIso (homologyMap middleAugmentation 0) := by
  letI : QuasiIso middleAugmentation := suppliedHorseshoe.middle.quasiIso
  exact (quasiIsoAt_iff_isIso_homologyMap middleAugmentation 0).1 inferInstance

def tensorFunctor : C ⥤ C := (tensoringLeft C).obj Z3

instance tensorFunctor_additive : tensorFunctor.Additive := by
  dsimp only [tensorFunctor]
  infer_instance

def tensorFreeIso : tensorFunctor.obj Z ≅ Z3 := ρ_ Z3

def freeUnit : Z3 ⟶ tensorFunctor.obj Z := tensorFreeIso.inv

theorem tensor_three : tensorFunctor.map three = 0 := by
  apply (cancel_mono tensorFreeIso.hom).1
  simp only [three, Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
    Category.id_comp, zero_comp]
  ext x
  change (3 : ℤ) • tensorFreeIso.hom x = 0
  simp only [zsmul_eq_mul]
  norm_num

theorem middleDifferential_decomposition :
    middleComplex.d 1 0 = -(biprod.inl : Z ⟶ Z ⊞ Z) + three ≫ biprod.inr := by
  apply biprod.hom_ext <;> simp [middleComplex, middleD, Preadditive.add_comp,
    Preadditive.neg_comp, Category.assoc]

theorem tensor_middleDifferential :
    tensorFunctor.map (middleComplex.d 1 0) =
      -tensorFunctor.map (biprod.inl : Z ⟶ Z ⊞ Z) := by
  rw [middleDifferential_decomposition, Functor.map_add, Functor.map_neg,
    Functor.map_comp, tensor_three, zero_comp, add_zero]

abbrev mappedRow : ShortComplex (ChainComplex C ℕ) := suppliedHorseshoe.mapped tensorFunctor

theorem mapped_right_d : mappedRow.X₃.d 1 0 = 0 := by
  change tensorFunctor.map (rightComplex.d 1 0) = 0
  rw [rightComplex_d_one_zero, tensor_three]

theorem mapped_left_d_zero : mappedRow.X₁.d 0 0 = 0 := by
  exact mappedRow.X₁.shape 0 0 (by simp)

theorem mapped_left_d_one : mappedRow.X₁.d 1 0 = 0 := by
  change tensorFunctor.map (((ChainComplex.single₀ C).obj Z).d 1 0) = 0
  rw [single_obj_d, Functor.map_zero]

theorem mapped_middle_d : mappedRow.X₂.d 1 0 =
    -tensorFunctor.map (biprod.inl : Z ⟶ Z ⊞ Z) := by
  change tensorFunctor.map (middleComplex.d 1 0) = _
  exact tensor_middleDifferential

theorem mapped_inclusion_zero : mappedRow.f.f 0 =
    tensorFunctor.map (biprod.inl : Z ⟶ Z ⊞ Z) := by
  change tensorFunctor.map (inclusion.f 0) = _
  rw [inclusion_f_zero]

theorem mapped_projection_one : mappedRow.g.f 1 = 𝟙 (tensorFunctor.obj Z) := by
  change tensorFunctor.map (𝟙 Z) = _
  exact tensorFunctor.map_id Z

def rightUnit : Z3 ⟶ mappedRow.X₃.homology 1 :=
  mappedRow.X₃.liftCycles freeUnit 0 (by simp)
    (by rw [mapped_right_d, comp_zero]) ≫ mappedRow.X₃.homologyπ 1

def leftUnit : Z3 ⟶ mappedRow.X₁.homology 0 :=
  mappedRow.X₁.liftCycles freeUnit 0 (by simp)
    (by rw [mapped_left_d_zero, comp_zero]) ≫ mappedRow.X₁.homologyπ 0

def leftDetector : mappedRow.X₁.homology 0 ⟶ Z3 :=
  mappedRow.X₁.homologyι 0 ≫
    mappedRow.X₁.descOpcycles tensorFreeIso.hom 1 (by simp)
      (by rw [mapped_left_d_one, zero_comp])

theorem leftUnit_detector : leftUnit ≫ leftDetector = 𝟙 Z3 := by
  simp only [leftUnit, leftDetector, Category.assoc, homology_π_ι_assoc,
    liftCycles_i_assoc, p_descOpcycles, freeUnit, Iso.inv_hom_id]

theorem leftUnit_ne_zero : leftUnit ≠ 0 := by
  intro h
  have he := congrArg (fun f => f ≫ leftDetector) h
  rw [leftUnit_detector, zero_comp] at he
  have hx := congrArg (fun f : Z3 ⟶ Z3 => f (1 : ZMod 3)) he
  change (1 : ZMod 3) = 0 at hx
  norm_num at hx

def boundary : mappedRow.X₃.homology 1 ⟶ mappedRow.X₁.homology 0 :=
  (suppliedHorseshoe.mapped_shortExact tensorFunctor).δ 1 0
    (ComplexShape.down_mk 1 0 rfl)

/-- The native connecting formula sends the original right H₁ unit to the
left class -1, using the actual middle differential and lift. -/
theorem boundary_on_rightUnit : rightUnit ≫ boundary = -leftUnit := by
  have hx₂ : freeUnit ≫ mappedRow.g.f 1 = freeUnit := by
    rw [mapped_projection_one, Category.comp_id]
  have hx₁ : (-freeUnit) ≫ mappedRow.f.f 0 = freeUnit ≫ mappedRow.X₂.d 1 0 := by
    rw [mapped_inclusion_zero, mapped_middle_d, Preadditive.neg_comp, Preadditive.comp_neg]
  have h := HomologicalComplex.HomologySequence.δ_eq
    (suppliedHorseshoe.mapped_shortExact tensorFunctor) 1 0 (ComplexShape.down_mk 1 0 rfl)
    freeUnit (by rw [mapped_right_d, comp_zero]) freeUnit hx₂ (-freeUnit) hx₁ 0 (by simp)
  have hneg : mappedRow.X₁.liftCycles (-freeUnit) 0 (by simp)
      (by rw [mapped_left_d_zero, comp_zero]) =
      -(mappedRow.X₁.liftCycles freeUnit 0 (by simp)
        (by rw [mapped_left_d_zero, comp_zero])) := by
    apply (cancel_mono (mappedRow.X₁.iCycles 0)).1
    simp only [liftCycles_i, Preadditive.neg_comp]
  simpa only [rightUnit, leftUnit, boundary, Category.assoc, hneg,
    Preadditive.neg_comp] using h

theorem boundary_on_rightUnit_detected :
    rightUnit ≫ boundary ≫ leftDetector = -(𝟙 Z3) := by
  rw [← Category.assoc, boundary_on_rightUnit, Preadditive.neg_comp, leftUnit_detector]

theorem boundary_on_rightUnit_ne_zero : rightUnit ≫ boundary ≠ 0 := by
  intro h
  have he := congrArg (fun f => f ≫ leftDetector) h
  have hn : -(𝟙 Z3) = (0 : Z3 ⟶ Z3) := by
    simpa only [Category.assoc, boundary_on_rightUnit_detected, zero_comp] using he
  have hx := congrArg (fun f : Z3 ⟶ Z3 => f (1 : ZMod 3)) hn
  change (-1 : ZMod 3) = 0 at hx
  norm_num at hx

theorem rightUnit_ne_zero : rightUnit ≠ 0 := by
  intro h
  apply boundary_on_rightUnit_ne_zero
  rw [h, zero_comp]

theorem boundary_ne_zero : boundary ≠ 0 := by
  intro h
  apply boundary_on_rightUnit_ne_zero
  rw [h, comp_zero]

/-- The native negative sign cannot be replaced by the positive unit. -/
theorem boundary_on_rightUnit_ne_positive : rightUnit ≫ boundary ≠ leftUnit := by
  intro h
  have he := congrArg (fun f => f ≫ leftDetector) h
  have hn : -(𝟙 Z3) = 𝟙 Z3 := by
    simpa only [Category.assoc, boundary_on_rightUnit_detected, leftUnit_detector] using he
  have hx := congrArg (fun f : Z3 ⟶ Z3 => f (1 : ZMod 3)) hn
  change (-1 : ZMod 3) = 1 at hx
  norm_num at hx

theorem supplied_delta_eq_LDdelta :
    suppliedHorseshoe.delta tensorFunctor 1 0 (ComplexShape.down_mk 1 0 rfl) =
      LDdelta tensorFunctor 0 ground ground_shortExact :=
  ProjectiveResolution.HorseshoeData.delta_eq_LDdelta suppliedHorseshoe tensorFunctor 0

theorem supplied_delta_ne_zero :
    suppliedHorseshoe.delta tensorFunctor 1 0 (ComplexShape.down_mk 1 0 rfl) ≠ 0 := by
  intro h
  apply boundary_ne_zero
  apply (cancel_epi (rightResolution.isoLeftDerivedObj tensorFunctor 1).hom).1
  apply (cancel_mono (leftResolution.isoLeftDerivedObj tensorFunctor 0).inv).1
  simpa only [ProjectiveResolution.HorseshoeData.delta, boundary, Category.assoc,
    comp_zero, zero_comp] using h

theorem LDdelta_ne_zero : LDdelta tensorFunctor 0 ground ground_shortExact ≠ 0 := by
  rw [← supplied_delta_eq_LDdelta]
  exact supplied_delta_ne_zero

def twoGround : ground ⟶ ground where
  τ₁ := (2 : ℤ) • 𝟙 Z
  τ₂ := (2 : ℤ) • 𝟙 Z
  τ₃ := (2 : ℤ) • 𝟙 Z3
  comm₁₂ := by simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]
  comm₂₃ := by simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

def twoRow : ShortComplex.mk inclusion projection inclusion_projection ⟶
    ShortComplex.mk inclusion projection inclusion_projection where
  τ₁ := (2 : ℤ) • 𝟙 leftResolution.complex
  τ₂ := (2 : ℤ) • 𝟙 middleComplex
  τ₃ := (2 : ℤ) • 𝟙 rightResolution.complex
  comm₁₂ := by simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]
  comm₂₃ := by simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

theorem twoRow_augmentation :
    twoRow ≫ suppliedHorseshoe.augmentationRowHom =
      suppliedHorseshoe.augmentationRowHom ≫
        (ChainComplex.single₀ C).mapShortComplex.map twoGround := by
  apply ShortComplex.Hom.ext
  · change ((2 : ℤ) • 𝟙 leftResolution.complex) ≫ leftResolution.π =
      leftResolution.π ≫ (ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)
    rw [Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
  · change ((2 : ℤ) • 𝟙 middleComplex) ≫ middleAugmentation =
      middleAugmentation ≫ (ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)
    rw [Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
  · change ((2 : ℤ) • 𝟙 rightResolution.complex) ≫ rightResolution.π =
      rightResolution.π ≫ (ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z3)
    rw [Functor.map_zsmul, Functor.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

def twoComparison : ProjectiveResolution.HorseshoeData.Hom
    (H := suppliedHorseshoe) (H' := suppliedHorseshoe) (φ := twoGround)
    (u := ProjectiveResolution.HorseshoeData.leftResolutionHom
      suppliedHorseshoe suppliedHorseshoe twoGround twoRow twoRow_augmentation)
    (w := ProjectiveResolution.HorseshoeData.rightResolutionHom
      suppliedHorseshoe suppliedHorseshoe twoGround twoRow twoRow_augmentation) :=
  ProjectiveResolution.HorseshoeData.strictHomOfAugmentedRow
    suppliedHorseshoe suppliedHorseshoe twoGround twoRow twoRow_augmentation

example : twoComparison.hom = (2 : ℤ) • 𝟙 middleComplex := rfl

example : suppliedHorseshoe.delta tensorFunctor 1 0 (ComplexShape.down_mk 1 0 rfl) ≫
    (tensorFunctor.leftDerived 0).map twoGround.τ₁ =
    (tensorFunctor.leftDerived 1).map twoGround.τ₃ ≫
      suppliedHorseshoe.delta tensorFunctor 1 0 (ComplexShape.down_mk 1 0 rfl) :=
  twoComparison.delta_naturality tensorFunctor 1 0 (ComplexShape.down_mk 1 0 rfl)

end SuppliedMiddleIntegerTensor
