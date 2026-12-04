/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The two augmentation quasi-isomorphism proofs adapt the degreewise argument in
`Mathlib/CategoryTheory/Abelian/Projective/Resolution.lean` (Mathlib):
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Markus Himmel, Kim Morrison, Jakob von Raumer, Joël Riou
-/

module

import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveShortComplexComparison
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A strict comparison with a forced nonzero cross component

The nonsplit row is `ℤ --×3→ ℤ → ℤ/3`. Its middle resolution has
degree-zero object `ℤ × ℤ`, differential `t ↦ (-t, 3t)` and augmentation
`(x,y) ↦ 3x+y`. The left resolution is the native degree-zero singleton;
the right resolution is the two-term multiplication-by-three complex.

The object comparison is multiplication by four on the two copies of `ℤ`
and the identity on `ℤ/3`. After earning the target augmentations' actual
quasi-isomorphisms and the source's degreewise retractions, the strict
comparison theorem chooses the middle map. Its strict squares and
augmentation determine the values on the independently defined two unit
vectors: `(1,0) ↦ (4,0)` and `(0,1) ↦ (1,1)`. In particular, its cross
component is nonzero; the diagonal four/identity candidate does not commute
with the differential.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace StrictProjectiveShortComplexComparisonTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev Z₂ : C := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev N : C := ModuleCat.of ℤ (ZMod 3)

private abbrev three : Z ⟶ Z := (3 : ℤ) • 𝟙 Z
private abbrev four : Z ⟶ Z := (4 : ℤ) • 𝟙 Z
private abbrev quotient : Z ⟶ N :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 3) 1)
private abbrev first : Z₂ ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private abbrev second : Z₂ ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private abbrev inLeft : Z ⟶ Z₂ := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private abbrev middleDifferential : Z ⟶ Z₂ :=
  ModuleCat.ofHom ((-(LinearMap.id : ℤ →ₗ[ℤ] ℤ)).prod
    ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))
private abbrev middleAugmentation : Z₂ ⟶ Z := (3 : ℤ) • first + second

private lemma three_apply (z : ℤ) : three.hom z = 3 * z := zsmul_eq_mul _ _
private lemma four_apply (z : ℤ) : four.hom z = 4 * z := zsmul_eq_mul _ _
private lemma quotient_apply (z : ℤ) : quotient.hom z = (z : ZMod 3) := by
  simp only [quotient, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  simp

private lemma middleDifferential_apply (z : ℤ) :
    middleDifferential.hom z = (-z, 3 * z) := by
  change (-z, (3 : ℤ) • z) = (-z, 3 * z)
  simp only [smul_eq_mul]

private lemma middleAugmentation_apply (x : ℤ × ℤ) :
    middleAugmentation.hom x = 3 * x.1 + x.2 := by
  change (3 : ℤ) • x.1 + x.2 = 3 * x.1 + x.2
  rw [smul_eq_mul]

private lemma three_quotient : three ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun z : ℤ => ?_)
  change quotient.hom (three.hom z) = 0
  rw [three_apply, quotient_apply]
  simp [ZMod.natCast_self 3]

private abbrev A : ShortComplex C := ShortComplex.mk three quotient three_quotient

private lemma row_exact : A.Exact := by
  apply (ShortComplex.moduleCat_exact_iff A).mpr
  intro z hz
  have hc : (z : ZMod 3) = 0 := (quotient_apply z).symm.trans hz
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hc
  exact ⟨w, (three_apply w).trans hw.symm⟩

private instance : Mono three := by
  apply (ModuleCat.mono_iff_injective three).mpr
  intro x y h
  have hxy : 3 * x = 3 * y := (three_apply x).symm.trans (h.trans (three_apply y))
  exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hxy

private instance : Epi quotient := by
  apply (ModuleCat.epi_iff_surjective quotient).mpr
  intro x
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := 3) x
  exact ⟨z, (quotient_apply z).trans hz⟩

private lemma row_nonsplit : ¬ ∃ s : N ⟶ Z, s ≫ quotient = 𝟙 N := by
  rintro ⟨s, hs⟩
  have h3 : (3 : ℤ) • s.hom (1 : ZMod 3) = 0 := by
    rw [← s.hom.map_smul]
    have hz : (3 : ℤ) • (1 : ZMod 3) = 0 := by decide
    rw [hz, map_zero]
  have hz : s.hom (1 : ZMod 3) = 0 := by
    change 3 * s.hom (1 : ZMod 3) = 0 at h3
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have h := ConcreteCategory.congr_hom hs (1 : ZMod 3)
  change quotient.hom (s.hom (1 : ZMod 3)) = 1 at h
  rw [hz, map_zero] at h
  exact (by decide : (0 : ZMod 3) ≠ 1) h

-- These finite families are fed directly to the native ChainComplex.of.
private def terms (X₀ X₁ : C) : ℕ → C
  | 0 => X₀
  | 1 => X₁
  | _ + 2 => 0

private def step {X₀ X₁ : C} (d : X₁ ⟶ X₀) :
    ∀ n, terms X₀ X₁ (n + 1) ⟶ terms X₀ X₁ n
  | 0 => d
  | _ + 1 => 0

private abbrev twoTerm {X₀ X₁ : C} (d : X₁ ⟶ X₀) : ChainComplex C ℕ :=
  ChainComplex.of (terms X₀ X₁) (step d) (fun n => by
    cases n <;> simp only [step, zero_comp])

private abbrev left : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z
private abbrev middle : ChainComplex C ℕ := twoTerm middleDifferential
private abbrev right : ChainComplex C ℕ := twoTerm three

private instance : Projective Z := inferInstance
private instance : Projective Z₂ :=
  Projective.of_iso (ModuleCat.biprodIsoProd Z Z) inferInstance

private instance (n : ℕ) : Projective (left.X n) := by
  cases n with
  | zero => change Projective Z; infer_instance
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z
        (n + 1) (Nat.succ_ne_zero n)).projective

private instance (n : ℕ) : Projective (middle.X n) := by
  cases n with
  | zero => change Projective Z₂; infer_instance
  | succ n =>
      cases n with
      | zero => change Projective Z; infer_instance
      | succ n => change Projective (0 : C); infer_instance

private instance : Mono middleDifferential := by
  apply (ModuleCat.mono_iff_injective middleDifferential).mpr
  intro x y h
  have hxy := (middleDifferential_apply x).symm.trans
    (h.trans (middleDifferential_apply y))
  have hn : -x = -y := congrArg Prod.fst hxy
  exact neg_injective hn

private instance : Epi middleAugmentation := by
  apply (ModuleCat.epi_iff_surjective middleAugmentation).mpr
  intro z
  exact ⟨(0, z), by simp [middleAugmentation_apply]⟩

private lemma middleDifferential_augmentation :
    middleDifferential ≫ middleAugmentation = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun z : ℤ => ?_)
  change middleAugmentation.hom (middleDifferential.hom z) = 0
  rw [middleDifferential_apply, middleAugmentation_apply]
  ring

private lemma middle_exact :
    (ShortComplex.mk middleDifferential middleAugmentation
      middleDifferential_augmentation).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  have h : 3 * x.1 + x.2 = 0 := (middleAugmentation_apply x).symm.trans hx
  refine ⟨-x.1, ?_⟩
  rw [middleDifferential_apply]
  exact Prod.ext (by simp) (by dsimp; linarith)

private lemma twoTerm_exact_succ {X₀ X₁ : C} (d : X₁ ⟶ X₀) [Mono d] (n : ℕ) :
    (twoTerm d).ExactAt (n + 1) := by
  cases n with
  | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
      simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
        twoTerm, ChainComplex.of_d, step] using
        ((ShortComplex.mk (0 : (0 : C) ⟶ X₁) d (by simp)).exact_iff_mono rfl).mpr
          (inferInstance : Mono d)
  | succ n =>
      rw [HomologicalComplex.exactAt_iff]
      apply ShortComplex.exact_of_isZero_X₂
      exact isZero_zero C

private abbrev middleAug : middle ⟶ left :=
  (ChainComplex.toSingle₀Equiv middle Z).symm ⟨middleAugmentation, by
    simpa only [middle, twoTerm, ChainComplex.of_d, step] using
      middleDifferential_augmentation⟩
private abbrev rightAug : right ⟶ (ChainComplex.single₀ C).obj N :=
  (ChainComplex.toSingle₀Equiv right N).symm ⟨quotient, by
    simpa only [right, twoTerm, ChainComplex.of_d, step] using three_quotient⟩

private lemma middleAug_zero : middleAug.f 0 = middleAugmentation := by
  simp only [middleAug, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
private lemma rightAug_zero : rightAug.f 0 = quotient := by
  simp only [rightAug, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

private instance : QuasiIso middleAug where
  quasiIsoAt n := by
    cases n with
    | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · dsimp
          refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).mpr
            ⟨middle_exact, inferInstance⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [middle, twoTerm]) (by simp)
        all_goals rfl
    | succ n =>
        rw [quasiIsoAt_iff_exactAt']
        · exact twoTerm_exact_succ middleDifferential n
        · exact ChainComplex.exactAt_succ_single_obj _ _

private instance : QuasiIso rightAug where
  quasiIsoAt n := by
    cases n with
    | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · dsimp
          refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).mpr
            ⟨row_exact, inferInstance⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [right, twoTerm]) (by simp)
        all_goals rfl
    | succ n =>
        rw [quasiIsoAt_iff_exactAt']
        · exact twoTerm_exact_succ three n
        · exact ChainComplex.exactAt_succ_single_obj _ _

private abbrev inclusion : left ⟶ middle :=
  (ChainComplex.fromSingle₀Equiv middle Z).symm inLeft
private def projectionComponents : ∀ n, middle.X n ⟶ right.X n
  | 0 => second
  | 1 => 𝟙 Z
  | _ + 2 => 0
private abbrev projection : middle ⟶ right :=
  ChainComplex.ofHom projectionComponents (fun n => by
    cases n with
    | zero =>
        simp only [projectionComponents, middle, right, twoTerm, ChainComplex.of_d, step]
        apply ModuleCat.hom_ext
        refine LinearMap.ext (fun z : ℤ => ?_)
        change 3 * z = 3 * z
        rfl
    | succ n => simp [projectionComponents, middle, right, twoTerm, step])

private lemma inclusion_zero : inclusion.f 0 = inLeft := by
  simp only [inclusion, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
private lemma projection_zero : projection.f 0 = second := rfl
private lemma projection_one : projection.f 1 = 𝟙 Z := rfl

private abbrev S : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk inclusion projection (by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, inclusion_zero, projection_zero,
      HomologicalComplex.zero_f]
    apply ModuleCat.hom_ext
    refine LinearMap.ext (fun z : ℤ => ?_)
    change (z, (0 : ℤ)).2 = 0
    rfl)

private instance : Mono inclusion := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  cases n with
  | zero =>
      rw [inclusion_zero]
      apply (ModuleCat.mono_iff_injective _).mpr
      intro x y h
      exact congrArg Prod.fst h
  | succ n =>
      refine ⟨fun f g _ => ?_⟩
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z
        (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt f g

private instance : Epi projection := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  cases n with
  | zero =>
      rw [projection_zero]
      apply (ModuleCat.epi_iff_surjective _).mpr
      intro z
      exact ⟨(0, z), rfl⟩
  | succ n =>
      cases n with
      | zero => rw [projection_one]; infer_instance
      | succ n =>
          refine ⟨fun f g _ => ?_⟩
          exact (isZero_zero C).eq_of_src f g

private lemma S_shortExact : S.ShortExact where
  mono_f := inferInstance
  epi_g := inferInstance
  exact := HomologicalComplex.exact_of_degreewise_exact S (fun n => by
    cases n with
    | zero =>
        apply (ShortComplex.moduleCat_exact_iff _).mpr
        intro x hx
        change x.2 = 0 at hx
        refine ⟨x.1, ?_⟩
        change (x.1, (0 : ℤ)) = x
        exact Prod.ext rfl hx.symm
    | succ n =>
        cases n with
        | zero =>
            apply (ShortComplex.exact_iff_mono _ ?_).mpr
            · change Mono (𝟙 Z); infer_instance
            · simp [S, inclusion]
        | succ n =>
            apply ShortComplex.exact_of_isZero_X₂
            exact isZero_zero C)

private abbrev augmentation : S ⟶ A.map (ChainComplex.single₀ C) :=
  ShortComplex.homMk (𝟙 left) middleAug rightAug
    (by
      apply HomologicalComplex.to_single_hom_ext
      simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
        middleAug_zero, inclusion_zero, HomologicalComplex.id_f, Category.id_comp]
      apply ModuleCat.hom_ext
      refine LinearMap.ext (fun z : ℤ => ?_)
      change three.hom z = middleAugmentation.hom (z, 0)
      simp [three_apply, middleAugmentation_apply])
    (by
      apply HomologicalComplex.to_single_hom_ext
      simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
        middleAug_zero, rightAug_zero, projection_zero]
      apply ModuleCat.hom_ext
      refine LinearMap.ext (fun x : ℤ × ℤ => ?_)
      change quotient.hom (middleAugmentation.hom x) = quotient.hom x.2
      rw [middleAugmentation_apply, quotient_apply, quotient_apply]
      simp [ZMod.natCast_self 3])

private def retraction : ∀ n, middle.X n ⟶ left.X n
  | 0 => first
  | _ + 1 => 0
private lemma inclusion_retraction (n : ℕ) :
    inclusion.f n ≫ retraction n = 𝟙 (left.X n) := by
  cases n with
  | zero =>
      simp only [inclusion_zero, retraction]
      apply ModuleCat.hom_ext
      refine LinearMap.ext (fun z : ℤ => ?_)
      change (z, (0 : ℤ)).1 = z
      rfl
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z
        (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _

private abbrev objectComparison : A ⟶ A := ShortComplex.homMk four four (𝟙 N)
  (by
    apply ModuleCat.hom_ext
    refine LinearMap.ext (fun z : ℤ => ?_)
    change three.hom (four.hom z) = four.hom (three.hom z)
    rw [three_apply, four_apply, four_apply, three_apply]
    ring)
  (by
    apply ModuleCat.hom_ext
    refine LinearMap.ext (fun z : ℤ => ?_)
    change quotient.hom (four.hom z) = quotient.hom z
    rw [four_apply, quotient_apply, quotient_apply]
    have h4 : (4 : ZMod 3) = 1 := by decide
    simp [h4])

-- Both raw unit inputs precede the comparison and its existential choice.
private def rawLeft : middle.X 0 := (1, 0)
private def rawRight : middle.X 0 := (0, 1)

private lemma comparison_exists : ∃ a : S ⟶ S,
    a.τ₁ = (ChainComplex.single₀ C).map four ∧ a.τ₃ = 𝟙 right ∧
      a.τ₂ ≫ middleAug = middleAug ≫ (ChainComplex.single₀ C).map four := by
  exact ChainComplex.exists_strict_projective_shortComplex_comparison A A S S
    S_shortExact augmentation augmentation retraction inclusion_retraction
    objectComparison ((ChainComplex.single₀ C).map four) (𝟙 right)
    (by simp [augmentation]) (by simp [augmentation])

private def comparison : S ⟶ S := comparison_exists.choose
private lemma comparison_left : comparison.τ₁ = (ChainComplex.single₀ C).map four :=
  comparison_exists.choose_spec.1
private lemma comparison_right : comparison.τ₃ = 𝟙 right :=
  comparison_exists.choose_spec.2.1
private lemma comparison_augmentation :
    comparison.τ₂ ≫ middleAug = middleAug ≫ (ChainComplex.single₀ C).map four :=
  comparison_exists.choose_spec.2.2

private lemma comparison_projection : comparison.τ₂ ≫ projection = projection := by
  have h := comparison.comm₂₃
  rw [comparison_right, Category.comp_id] at h
  exact h

private lemma comparison_left_value : (comparison.τ₂.f 0).hom rawLeft = (4, 0) := by
  have h := comparison.comm₁₂
  rw [comparison_left] at h
  have h₀ := congrArg (fun f : left ⟶ middle => f.f 0) h
  simp only [HomologicalComplex.comp_f, inclusion_zero,
    ChainComplex.single₀_map_f_zero] at h₀
  have hv := ConcreteCategory.congr_hom h₀ (1 : ℤ)
  change (four.hom 1, (0 : ℤ)) = (comparison.τ₂.f 0).hom rawLeft at hv
  simpa only [four_apply, mul_one] using hv.symm

private lemma comparison_second_value (x : ℤ × ℤ) :
    ((comparison.τ₂.f 0).hom x).2 = x.2 := by
  have h₀ := congrArg (fun f : middle ⟶ right => f.f 0) comparison_projection
  simp only [HomologicalComplex.comp_f, projection_zero] at h₀
  have h := ConcreteCategory.congr_hom h₀ x
  change ((comparison.τ₂.f 0).hom x).2 = x.2 at h
  exact h

private lemma comparison_augmentation_value (x : ℤ × ℤ) :
    3 * ((comparison.τ₂.f 0).hom x).1 + ((comparison.τ₂.f 0).hom x).2 =
      4 * (3 * x.1 + x.2) := by
  have h₀ := congrArg (fun f : middle ⟶ left => f.f 0) comparison_augmentation
  simp only [HomologicalComplex.comp_f, middleAug_zero,
    ChainComplex.single₀_map_f_zero] at h₀
  have h := ConcreteCategory.congr_hom h₀ x
  change middleAugmentation.hom ((comparison.τ₂.f 0).hom x) =
    four.hom (middleAugmentation.hom x) at h
  simpa only [middleAugmentation_apply, four_apply] using h

private lemma comparison_right_value : (comparison.τ₂.f 0).hom rawRight = (1, 1) := by
  have hy : ((comparison.τ₂.f 0).hom rawRight).2 = 1 := comparison_second_value rawRight
  have ha := comparison_augmentation_value rawRight
  change 3 * ((comparison.τ₂.f 0).hom rawRight).1 +
    ((comparison.τ₂.f 0).hom rawRight).2 = 4 * (3 * 0 + 1) at ha
  exact Prod.ext (by linarith) hy

private lemma comparison_formula (x y : ℤ) :
    (comparison.τ₂.f 0).hom (x, y) = (4 * x + y, y) := by
  have hxy : (x, y) = x • rawLeft + y • rawRight := by
    exact Prod.ext (by simp [rawLeft, rawRight, smul_eq_mul])
      (by simp [rawLeft, rawRight, smul_eq_mul])
  rw [hxy, map_add, (comparison.τ₂.f 0).hom.map_smul,
    (comparison.τ₂.f 0).hom.map_smul, comparison_left_value, comparison_right_value]
  exact Prod.ext (by simp [smul_eq_mul, mul_comm]) (by simp [smul_eq_mul])

private lemma comparison_one : comparison.τ₂.f 1 = 𝟙 Z := by
  have h := congrArg (fun f : middle ⟶ right => f.f 1) comparison_projection
  simp only [HomologicalComplex.comp_f, projection_one] at h
  simpa only [Category.comp_id] using h

-- The independently defined diagonal candidate is a control, not a chain map.
private abbrev diagonal : Z₂ ⟶ Z₂ :=
  ModuleCat.ofHom (((4 : ℤ) • (LinearMap.fst ℤ ℤ ℤ)).prod
    (LinearMap.snd ℤ ℤ ℤ))

example : ¬ ∃ s : N ⟶ Z, s ≫ quotient = 𝟙 N := row_nonsplit

example : (comparison.τ₂.f 0).hom rawLeft = (4, 0) := comparison_left_value

example : (comparison.τ₂.f 0).hom rawRight = (1, 1) := comparison_right_value

example : ((comparison.τ₂.f 0).hom rawRight).1 ≠ 0 := by
  rw [comparison_right_value]
  norm_num

example (x y : ℤ) : (comparison.τ₂.f 0).hom (x, y) = (4 * x + y, y) :=
  comparison_formula x y

example : comparison.τ₂.f 1 = 𝟙 Z := comparison_one

example : comparison.τ₂ ≠ 𝟙 middle := by
  intro h
  have hv := ConcreteCategory.congr_hom
    (congrArg (fun f : middle ⟶ middle => f.f 0) h) rawLeft
  change (comparison.τ₂.f 0).hom rawLeft = rawLeft at hv
  rw [comparison_left_value] at hv
  have hx := congrArg Prod.fst hv
  change (4 : ℤ) = 1 at hx
  norm_num at hx

example : ¬ (𝟙 Z ≫ middleDifferential = middleDifferential ≫ diagonal) := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change ((-1 : ℤ), (3 : ℤ)) = ((-4 : ℤ), (3 : ℤ)) at hv
  have hx := congrArg Prod.fst hv
  norm_num at hx

end StrictProjectiveShortComplexComparisonTests
