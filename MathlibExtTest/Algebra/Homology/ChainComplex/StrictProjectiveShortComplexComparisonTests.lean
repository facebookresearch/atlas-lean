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
import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveRelativeComparisonHomotopy
import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveEndpointComparisonClass
import MathlibExt.Algebra.Homology.ShortComplex.EndpointHomotopyFunctor
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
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
open scoped ZeroObject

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
  simp [show (3 : ZMod 3) = 0 by decide]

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
private abbrev terms (X₀ X₁ : C) : ℕ → C
  | 0 => X₀
  | 1 => X₁
  | _ + 2 => 0

private abbrev step {X₀ X₁ : C} (d : X₁ ⟶ X₀) :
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
      exact Limits.isZero_zero C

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
          exact (Limits.isZero_zero C).eq_of_src f g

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
            exact Limits.isZero_zero C)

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
      simp [show (3 : ZMod 3) = 0 by decide])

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
  haveI : QuasiIso augmentation.τ₁ := inferInstanceAs (QuasiIso (𝟙 left))
  haveI : QuasiIso augmentation.τ₂ := inferInstanceAs (QuasiIso middleAug)
  haveI : QuasiIso augmentation.τ₃ := inferInstanceAs (QuasiIso rightAug)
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


-- A positive-degree kernel permits a genuinely nonzero relative homotopy.
-- The original source and its nonsplit four/identity comparison are retained.
private abbrev identityDisk : ChainComplex C ℕ := twoTerm (𝟙 Z)

private def diskHom : ∀ i j, identityDisk.X i ⟶ identityDisk.X j
  | 0, 1 => 𝟙 Z
  | _, _ => 0

private lemma diskHom_shape :
    ∀ i j, ¬ (ComplexShape.down ℕ).Rel j i → diskHom i j = 0 := by
  intro i j h
  match i, j with
  | 0, 1 => exact False.elim (h rfl)
  | 0, 0 => rfl
  | 0, j + 2 => rfl
  | i + 1, j => rfl

private lemma disk_boundary :
    Homotopy.nullHomotopicMap diskHom = 𝟙 identityDisk := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.id_f]
  cases n with
  | zero =>
      rw [ChainComplex.nullHomotopicMap_f_zero]
      simp only [diskHom, identityDisk, twoTerm, ChainComplex.of_d, step,
        Category.id_comp]
  | succ n =>
      cases n with
      | zero =>
          rw [ChainComplex.nullHomotopicMap_f_succ]
          simp only [diskHom, identityDisk, twoTerm, ChainComplex.of_d, step,
            Category.comp_id, zero_comp, add_zero]
      | succ n => exact (Limits.isZero_zero C).eq_of_src _ _

private def diskContraction : Homotopy (𝟙 identityDisk) 0 :=
  (Homotopy.ofEq disk_boundary.symm).trans (Homotopy.nullHomotopy diskHom diskHom_shape)

private abbrev kernelLeft : ChainComplex C ℕ := left ⊞ identityDisk
private abbrev kernelMiddle : ChainComplex C ℕ := middle ⊞ identityDisk
private abbrev kernelInclusion : kernelLeft ⟶ kernelMiddle :=
  biprod.map inclusion (𝟙 identityDisk)
private abbrev kernelProjection : kernelMiddle ⟶ right :=
  (biprod.fst : kernelMiddle ⟶ middle) ≫ projection
private abbrev kernelLeftAug : kernelLeft ⟶ left := biprod.fst
private abbrev kernelMiddleAug : kernelMiddle ⟶ left :=
  (biprod.fst : kernelMiddle ⟶ middle) ≫ middleAug

private lemma kernel_zero : kernelInclusion ≫ kernelProjection = 0 := by
  rw [kernelProjection, ← Category.assoc, kernelInclusion, biprod.map_fst,
    Category.assoc, S.zero, comp_zero]

private abbrev kernelRow : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk kernelInclusion kernelProjection kernel_zero

private instance : Mono kernelInclusion := by
  refine ⟨fun u v huv => ?_⟩
  apply biprod.hom_ext
  · apply (cancel_mono inclusion).1
    have h := congrArg (fun f => f ≫ (biprod.fst : kernelMiddle ⟶ middle)) huv
    simpa only [kernelInclusion, Category.assoc, biprod.map_fst] using h
  · have h := congrArg (fun f => f ≫ (biprod.snd : kernelMiddle ⟶ identityDisk)) huv
    simpa only [kernelInclusion, Category.assoc, biprod.map_snd, Category.comp_id] using h

private def kernelLift {X : ChainComplex C ℕ} (x : X ⟶ kernelMiddle)
    (hx : x ≫ kernelProjection = 0) : X ⟶ kernelLeft :=
  biprod.lift
    (S_shortExact.exact.lift (x ≫ (biprod.fst : kernelMiddle ⟶ middle))
      (by simpa only [kernelProjection, Category.assoc] using hx))
    (x ≫ (biprod.snd : kernelMiddle ⟶ identityDisk))

private lemma kernelLift_inclusion {X : ChainComplex C ℕ} (x : X ⟶ kernelMiddle)
    (hx : x ≫ kernelProjection = 0) : kernelLift x hx ≫ kernelInclusion = x := by
  apply biprod.hom_ext
  · rw [Category.assoc, kernelInclusion, biprod.map_fst, ← Category.assoc,
      kernelLift, biprod.lift_fst, ShortComplex.Exact.lift_f]
  · rw [Category.assoc, kernelInclusion, biprod.map_snd, ← Category.assoc,
      kernelLift, biprod.lift_snd, Category.comp_id]

private lemma kernel_exact : kernelRow.Exact := by
  apply ShortComplex.exact_of_f_is_kernel kernelRow
  exact KernelFork.IsLimit.ofι' kernelInclusion kernel_zero
    (fun x hx => ⟨kernelLift x hx, kernelLift_inclusion x hx⟩)

private def kernelLeftProjectionEquiv : HomotopyEquiv kernelLeft left := by
  let hd : Homotopy
      ((biprod.snd : kernelLeft ⟶ identityDisk) ≫
        (biprod.inr : identityDisk ⟶ kernelLeft)) 0 := by
    simpa only [Category.comp_id, comp_zero, zero_comp] using
      (diskContraction.compLeft (biprod.snd : kernelLeft ⟶ identityDisk)).compRight
        (biprod.inr : identityDisk ⟶ kernelLeft)
  let hsum : Homotopy (𝟙 kernelLeft)
      ((biprod.fst : kernelLeft ⟶ left) ≫ (biprod.inl : left ⟶ kernelLeft)) := by
    simpa only [biprod.total, add_zero] using
      (Homotopy.refl
        ((biprod.fst : kernelLeft ⟶ left) ≫ (biprod.inl : left ⟶ kernelLeft))).add hd
  exact
    { hom := kernelLeftAug
      inv := biprod.inl
      homotopyHomInvId := hsum.symm
      homotopyInvHomId := Homotopy.ofEq biprod.inl_fst }

private instance : QuasiIso kernelLeftAug :=
  inferInstanceAs (QuasiIso kernelLeftProjectionEquiv.hom)

private instance : Mono ((ChainComplex.single₀ C).map three) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  cases n with
  | zero => simpa only [ChainComplex.single₀_obj_zero, ChainComplex.single₀_map_f_zero]
      using (inferInstance : Mono three)
  | succ n =>
      refine ⟨fun f g _ => ?_⟩
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z
        (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt f g

private lemma kernel_augmentation :
    kernelInclusion ≫ kernelMiddleAug = kernelLeftAug ≫ (ChainComplex.single₀ C).map three := by
  rw [kernelMiddleAug, ← Category.assoc, kernelInclusion, biprod.map_fst, Category.assoc]
  have h : inclusion ≫ middleAug = (ChainComplex.single₀ C).map three := by
    simpa only [augmentation, Category.id_comp] using augmentation.comm₁₂.symm
  rw [h]

private def upperComparison : S ⟶ kernelRow :=
  ShortComplex.homMk
    (comparison.τ₁ ≫ (biprod.inl : left ⟶ kernelLeft))
    (comparison.τ₂ ≫ (biprod.inl : middle ⟶ kernelMiddle))
    (𝟙 right)
    (by
      rw [kernelInclusion, Category.assoc, biprod.inl_map, ← Category.assoc,
        comparison.comm₁₂, Category.assoc])
    (by
      calc
        (comparison.τ₂ ≫ (biprod.inl : middle ⟶ kernelMiddle)) ≫ kernelProjection =
            comparison.τ₂ ≫ projection := by
          simp only [kernelProjection, Category.assoc, biprod.inl_fst_assoc]
        _ = projection ≫ 𝟙 right := by rw [comparison_projection, Category.comp_id])

-- This primitive is a null-homotopic map into the positive-degree disk,
-- constructed before either the relative homotopy theorem or its choice.
private def lowerCrossHom : ∀ i j, right.X i ⟶ kernelLeft.X j
  | 0, 1 => (biprod.inr : identityDisk ⟶ kernelLeft).f 1
  | _, _ => 0

private lemma lowerCrossHom_shape :
    ∀ i j, ¬ (ComplexShape.down ℕ).Rel j i → lowerCrossHom i j = 0 := by
  intro i j h
  match i, j with
  | 0, 1 => exact False.elim (h rfl)
  | 0, 0 => rfl
  | 0, j + 2 => rfl
  | i + 1, j => rfl

private abbrev lowerCross : right ⟶ kernelLeft := Homotopy.nullHomotopicMap lowerCrossHom
private def lowerCrossNullHomotopy : Homotopy lowerCross 0 :=
  Homotopy.nullHomotopy lowerCrossHom lowerCrossHom_shape

private lemma lowerCross_augmentation : lowerCross ≫ kernelLeftAug = 0 := by
  have h := ChainComplex.eq_of_homotopy_toSingleZero
    (lowerCrossNullHomotopy.compRight kernelLeftAug)
  simpa only [zero_comp] using h

private abbrev lowerBoundary : middle ⟶ kernelMiddle :=
  (projection ≫ lowerCross) ≫ kernelInclusion

private lemma lowerBoundary_inclusion : inclusion ≫ lowerBoundary = 0 := by
  rw [lowerBoundary, ← Category.assoc, ← Category.assoc, S.zero, zero_comp, zero_comp]
private lemma lowerBoundary_projection : lowerBoundary ≫ kernelProjection = 0 := by
  rw [lowerBoundary, Category.assoc, kernel_zero, comp_zero]
private lemma lowerBoundary_augmentation : lowerBoundary ≫ kernelMiddleAug = 0 := by
  rw [lowerBoundary, Category.assoc, kernel_augmentation, ← Category.assoc,
    Category.assoc projection lowerCross kernelLeftAug,
    lowerCross_augmentation, comp_zero, zero_comp]

private def lowerComparison : S ⟶ kernelRow :=
  ShortComplex.homMk upperComparison.τ₁ (upperComparison.τ₂ - lowerBoundary) upperComparison.τ₃
    (by
      rw [Preadditive.comp_sub, lowerBoundary_inclusion, sub_zero]
      exact upperComparison.comm₁₂)
    (by
      rw [Preadditive.sub_comp, lowerBoundary_projection, sub_zero]
      exact upperComparison.comm₂₃)

private lemma comparisons_augmentation :
    upperComparison.τ₂ ≫ kernelMiddleAug = lowerComparison.τ₂ ≫ kernelMiddleAug := by
  change _ = (upperComparison.τ₂ - lowerBoundary) ≫ kernelMiddleAug
  rw [Preadditive.sub_comp, lowerBoundary_augmentation, sub_zero]

private abbrev middleDiskReader (n : ℕ) : kernelMiddle.X n ⟶ identityDisk.X n :=
  (biprod.snd : kernelMiddle ⟶ identityDisk).f n
private abbrev leftDiskReader (n : ℕ) : kernelLeft.X n ⟶ identityDisk.X n :=
  (biprod.snd : kernelLeft ⟶ identityDisk).f n

private lemma identityDisk_d : identityDisk.d 1 0 = 𝟙 Z := by
  simp only [identityDisk, twoTerm, ChainComplex.of_d, step]

private lemma kernelMiddle_d_reader :
    kernelMiddle.d 1 0 ≫ middleDiskReader 0 = middleDiskReader 1 := by
  rw [← (biprod.snd : kernelMiddle ⟶ identityDisk).comm 1 0,
    identityDisk_d, Category.comp_id]
private lemma kernelLeft_d_reader :
    kernelLeft.d 1 0 ≫ leftDiskReader 0 = leftDiskReader 1 := by
  rw [← (biprod.snd : kernelLeft ⟶ identityDisk).comm 1 0,
    identityDisk_d, Category.comp_id]

private lemma lowerCross_zero_reader : lowerCross.f 0 ≫ leftDiskReader 0 = 𝟙 Z := by
  rw [lowerCross, ChainComplex.nullHomotopicMap_f_zero, Category.assoc,
    kernelLeft_d_reader]
  change (biprod.inr : identityDisk ⟶ kernelLeft).f 1 ≫
    (biprod.snd : kernelLeft ⟶ identityDisk).f 1 = 𝟙 Z
  exact HomologicalComplex.biprod_inr_snd_f left identityDisk 1

private lemma kernelInclusion_reader (n : ℕ) :
    kernelInclusion.f n ≫ middleDiskReader n = leftDiskReader n := by
  have h : kernelInclusion ≫ (biprod.snd : kernelMiddle ⟶ identityDisk) =
      (biprod.snd : kernelLeft ⟶ identityDisk) := by
    simp only [kernelInclusion, biprod.map_snd, Category.comp_id]
  simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom h n

private lemma lowerBoundary_zero_reader : lowerBoundary.f 0 ≫ middleDiskReader 0 = second := by
  rw [lowerBoundary, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, kernelInclusion_reader, Category.assoc, lowerCross_zero_reader,
    Category.comp_id, projection_zero]

private lemma upperComparison_zero_reader :
    upperComparison.τ₂.f 0 ≫ middleDiskReader 0 = 0 := by
  have h : upperComparison.τ₂ ≫ (biprod.snd : kernelMiddle ⟶ identityDisk) = 0 := by
    simp only [upperComparison, ShortComplex.homMk, Category.assoc, biprod.inl_snd, comp_zero]
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
    HomologicalComplex.congr_hom h 0

private lemma lowerComparison_zero_reader :
    lowerComparison.τ₂.f 0 ≫ middleDiskReader 0 = -second := by
  change (upperComparison.τ₂ - lowerBoundary).f 0 ≫ middleDiskReader 0 = -second
  rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp,
    upperComparison_zero_reader, lowerBoundary_zero_reader, zero_sub]

private lemma comparisons_distinct : upperComparison.τ₂ ≠ lowerComparison.τ₂ := by
  intro h
  have h₀ := congrArg (fun f : middle ⟶ kernelMiddle => f.f 0 ≫ middleDiskReader 0) h
  rw [upperComparison_zero_reader, lowerComparison_zero_reader] at h₀
  have hv := ConcreteCategory.congr_hom h₀ rawRight
  change (0 : ℤ) = -1 at hv
  norm_num at hv

private lemma positiveKernel_relative_exists : ∃ H : Homotopy upperComparison.τ₂ lowerComparison.τ₂,
    (∀ i j, inclusion.f i ≫ H.hom i j = 0) ∧
      (∀ i j, H.hom i j ≫ kernelProjection.f j = 0) := by
  exact ChainComplex.exists_relative_homotopy_of_strict_comparisons S kernelRow S_shortExact
    kernel_exact retraction inclusion_retraction kernelLeftAug three kernelMiddleAug
    kernel_augmentation upperComparison lowerComparison rfl rfl comparisons_augmentation

private def positiveKernelHomotopy : Homotopy upperComparison.τ₂ lowerComparison.τ₂ :=
  positiveKernel_relative_exists.choose

private lemma positiveKernelHomotopy_reader :
    positiveKernelHomotopy.hom 0 1 ≫ middleDiskReader 1 = second := by
  have h := positiveKernelHomotopy.comm 0
  have hn : dNext 0 positiveKernelHomotopy.hom = 0 :=
    dNext_eq_zero positiveKernelHomotopy.hom 0 (by simp)
  have hp : prevD 0 positiveKernelHomotopy.hom =
      positiveKernelHomotopy.hom 0 1 ≫ kernelMiddle.d 1 0 :=
    prevD_eq positiveKernelHomotopy.hom
      (show (ComplexShape.down ℕ).Rel 1 0 by rfl)
  rw [hn, hp, zero_add] at h
  have hreader := congrArg
    (fun f : middle.X 0 ⟶ kernelMiddle.X 0 => f ≫ middleDiskReader 0) h
  rw [upperComparison_zero_reader, Preadditive.add_comp, Category.assoc,
    kernelMiddle_d_reader, lowerComparison_zero_reader] at hreader
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hreader.symm)

private lemma positiveKernelHomotopy_raw_value :
    (positiveKernelHomotopy.hom 0 1 ≫ middleDiskReader 1).hom rawRight = 1 := by
  rw [positiveKernelHomotopy_reader]
  rfl
private lemma positiveKernelHomotopy_nonzero : positiveKernelHomotopy.hom 0 1 ≠ 0 := by
  intro h
  have hv := positiveKernelHomotopy_raw_value
  rw [h, zero_comp] at hv
  change (0 : ℤ) = 1 at hv
  norm_num at hv

/-- Two distinct strict comparisons with the original four/identity
endpoints agree after augmentation. Their theorem-chosen relative homotopy
annihilates both endpoints and has disk value one on the preformed raw
right unit. Its nonzero component is earned from the homotopy equation. -/
example : upperComparison.τ₁ = lowerComparison.τ₁ ∧
    upperComparison.τ₃ = lowerComparison.τ₃ ∧
    upperComparison.τ₂ ≫ kernelMiddleAug = lowerComparison.τ₂ ≫ kernelMiddleAug ∧
    upperComparison.τ₂ ≠ lowerComparison.τ₂ ∧
    (∀ i j, inclusion.f i ≫ positiveKernelHomotopy.hom i j = 0) ∧
    (∀ i j, positiveKernelHomotopy.hom i j ≫ kernelProjection.f j = 0) ∧
    positiveKernelHomotopy.hom 0 1 ≠ 0 ∧
    (positiveKernelHomotopy.hom 0 1 ≫ middleDiskReader 1).hom rawRight = 1 := by
  exact ⟨rfl, rfl, comparisons_augmentation, comparisons_distinct,
    positiveKernel_relative_exists.choose_spec.1, positiveKernel_relative_exists.choose_spec.2,
    positiveKernelHomotopy_nonzero, positiveKernelHomotopy_raw_value⟩

/- The raw middle maps remain distinct, although the actual augmentation-fixed
endpoint comparison class is unique. The class equality below is earned from
the source/target data, rather than supplied as a homotopy or value premise. -/
private lemma endpointComparison_class_equal :
    (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map upperComparison =
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map lowerComparison := by
  have hsub := ChainComplex.subsingleton_augmentedEndpointComparisonClasses
    S kernelRow S_shortExact kernel_exact retraction inclusion_retraction
    kernelLeftAug three kernelMiddleAug kernel_augmentation
    upperComparison.τ₁ upperComparison.τ₃ (upperComparison.τ₂ ≫ kernelMiddleAug)
  have hupper :
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map upperComparison ∈
        ChainComplex.augmentedEndpointComparisonClasses S kernelRow
          upperComparison.τ₁ upperComparison.τ₃ kernelMiddleAug
          (upperComparison.τ₂ ≫ kernelMiddleAug) :=
    ⟨upperComparison, rfl, rfl, rfl, rfl⟩
  have hlower :
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map lowerComparison ∈
        ChainComplex.augmentedEndpointComparisonClasses S kernelRow
          upperComparison.τ₁ upperComparison.τ₃ kernelMiddleAug
          (upperComparison.τ₂ ≫ kernelMiddleAug) :=
    ⟨lowerComparison, rfl, rfl, comparisons_augmentation.symm, rfl⟩
  exact congrArg Subtype.val (hsub.allEq ⟨_, hupper⟩ ⟨_, hlower⟩)

/-- The theorem-constructed four/identity comparison and its lower-cross
perturbation have the same relative comparison class. Their raw disk values
at the original right unit are zero and minus one, so the middle maps are
not literally equal. No comparison class or raw value is an input. -/
example : upperComparison.τ₂ ≠ lowerComparison.τ₂ ∧
    (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map upperComparison =
      (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map lowerComparison ∧
    (upperComparison.τ₂.f 0 ≫ middleDiskReader 0).hom rawRight = 0 ∧
    (lowerComparison.τ₂.f 0 ≫ middleDiskReader 0).hom rawRight = -1 := by
  refine ⟨comparisons_distinct, endpointComparison_class_equal, ?_, ?_⟩
  · rw [upperComparison_zero_reader]
    rfl
  · rw [lowerComparison_zero_reader]
    rfl

-- The actual source and target universes differ. The functor and raw target
-- units are fixed before forming any mapped representative or comparison class.
private abbrev LiftedC := ModuleCat.{1} ℤ
private abbrev universeLift : C ⥤ LiftedC := ModuleCat.uliftFunctor.{1, 0, 0} ℤ
private abbrev liftComplex := universeLift.mapHomologicalComplex (ComplexShape.down ℕ)
private abbrev liftedRow := S.map liftComplex
private def liftedRawLeft : liftedRow.X₂.X 0 := ULift.up rawLeft
private def liftedRawRight : liftedRow.X₂.X 0 := ULift.up rawRight
private def liftedLeftUnit : liftedRow.X₁.X 0 := ULift.up (1 : ℤ)

private lemma universeLift_map_apply {X Y : C} (f : X ⟶ Y) (x : X) :
    (universeLift.map f).hom (ULift.up x) = ULift.up (f.hom x) := rfl

private abbrev liftedRepresentative : liftedRow ⟶ liftedRow :=
  (liftComplex.mapShortComplex).map comparison
private abbrev sourcePrescribedAugmentation :=
  middleAug ≫ (ChainComplex.single₀ C).map four
private abbrev sourceComparisonClass :=
  (ShortComplex.endpointHomotopyQuotient C (ComplexShape.down ℕ)).map comparison
private abbrev liftedComparisonClass :=
  (ShortComplex.endpointHomotopyFunctor universeLift (ComplexShape.down ℕ)).map
    sourceComparisonClass
private abbrev zeroLiftedComparisonClass :=
  (ShortComplex.endpointHomotopyQuotient LiftedC (ComplexShape.down ℕ)).map
    (0 : liftedRow ⟶ liftedRow)
private abbrev liftedSingletonIso :=
  (HomologicalComplex.singleMapHomologicalComplex universeLift (ComplexShape.down ℕ) 0).app Z
private abbrev liftedAugmentation := liftComplex.map middleAug ≫ liftedSingletonIso.hom
private abbrev liftedPrescribedAugmentation :=
  liftedAugmentation ≫ (ChainComplex.single₀ LiftedC).map (universeLift.map four)

private lemma sourceComparisonClass_mem :
    sourceComparisonClass ∈ ChainComplex.augmentedEndpointComparisonClasses S S
      ((ChainComplex.single₀ C).map four) (𝟙 right) middleAug sourcePrescribedAugmentation :=
  ⟨comparison, comparison_left, comparison_right, comparison_augmentation, rfl⟩

private lemma lifted_prescribed_augmentation :
    liftComplex.map sourcePrescribedAugmentation ≫ liftedSingletonIso.hom =
      liftedPrescribedAugmentation := by
  have h : liftComplex.map ((ChainComplex.single₀ C).map four) ≫ liftedSingletonIso.hom =
      liftedSingletonIso.hom ≫ (ChainComplex.single₀ LiftedC).map (universeLift.map four) :=
    (HomologicalComplex.singleMapHomologicalComplex universeLift
      (ComplexShape.down ℕ) 0).hom.naturality four
  change liftComplex.map (middleAug ≫ (ChainComplex.single₀ C).map four) ≫
    liftedSingletonIso.hom =
      (liftComplex.map middleAug ≫ liftedSingletonIso.hom) ≫
        (ChainComplex.single₀ LiftedC).map (universeLift.map four)
  rw [Functor.map_comp, Category.assoc, h, ← Category.assoc]

private lemma liftedComparisonClass_mem :
    liftedComparisonClass ∈ ChainComplex.augmentedEndpointComparisonClasses
      liftedRow liftedRow (liftComplex.map ((ChainComplex.single₀ C).map four))
      (liftComplex.map (𝟙 right)) liftedAugmentation liftedPrescribedAugmentation := by
  have h := ChainComplex.map_mem_augmentedEndpointComparisonClasses universeLift S S
    ((ChainComplex.single₀ C).map four) (𝟙 right) middleAug sourcePrescribedAugmentation
    sourceComparisonClass sourceComparisonClass_mem
  change liftedComparisonClass ∈ ChainComplex.augmentedEndpointComparisonClasses
    liftedRow liftedRow (liftComplex.map ((ChainComplex.single₀ C).map four))
      (liftComplex.map (𝟙 right)) liftedAugmentation
      (liftComplex.map sourcePrescribedAugmentation ≫ liftedSingletonIso.hom) at h
  rw [lifted_prescribed_augmentation] at h
  exact h

private lemma liftedComparisonClass_eq :
    liftedComparisonClass =
      (ShortComplex.endpointHomotopyQuotient LiftedC (ComplexShape.down ℕ)).map
        liftedRepresentative := rfl

private lemma lifted_left_unit_value :
    (liftedRepresentative.τ₁.f 0).hom liftedLeftUnit = ULift.up (4 : ℤ) := by
  change (universeLift.map (comparison.τ₁.f 0)).hom (ULift.up (1 : ℤ)) = ULift.up (4 : ℤ)
  have h : comparison.τ₁.f 0 = four := by
    simpa only [ChainComplex.single₀_obj_zero, ChainComplex.single₀_map_f_zero] using
      congrArg (fun f : left ⟶ left => f.f 0) comparison_left
  rw [h, universeLift_map_apply, four_apply]
  norm_num

private lemma lifted_middle_left_value :
    (liftedRepresentative.τ₂.f 0).hom liftedRawLeft = ULift.up ((4, 0) : ℤ × ℤ) := by
  change (universeLift.map (comparison.τ₂.f 0)).hom (ULift.up rawLeft) =
    ULift.up ((4, 0) : ℤ × ℤ)
  rw [universeLift_map_apply, comparison_left_value]
private lemma lifted_middle_right_value :
    (liftedRepresentative.τ₂.f 0).hom liftedRawRight = ULift.up ((1, 1) : ℤ × ℤ) := by
  change (universeLift.map (comparison.τ₂.f 0)).hom (ULift.up rawRight) =
    ULift.up ((1, 1) : ℤ × ℤ)
  rw [universeLift_map_apply, comparison_right_value]

private lemma liftedRepresentative_middle_nonzero : liftedRepresentative.τ₂ ≠ 0 := by
  intro h
  have hz : (liftedRepresentative.τ₂.f 0).hom liftedRawLeft = 0 := by
    rw [h]
    rfl
  have hv := congrArg (fun x : ULift (ℤ × ℤ) => x.down.1)
    (lifted_middle_left_value.symm.trans hz)
  change (4 : ℤ) = 0 at hv
  norm_num at hv
private lemma liftedRepresentative_middle_nonidentity :
    liftedRepresentative.τ₂ ≠ 𝟙 liftedRow.X₂ := by
  intro h
  have hv := congrArg
    (fun f : liftedRow.X₂ ⟶ liftedRow.X₂ => (f.f 0).hom liftedRawLeft) h
  rw [lifted_middle_left_value, HomologicalComplex.id_f, ModuleCat.hom_id,
    LinearMap.id_apply] at hv
  have hx := congrArg (fun x : ULift (ℤ × ℤ) => x.down.1) hv
  change (4 : ℤ) = 1 at hx
  norm_num at hx

private lemma liftedComparisonClass_nonzero :
    liftedComparisonClass ≠ zeroLiftedComparisonClass := by
  intro h
  rw [liftedComparisonClass_eq] at h
  have hleft : liftedRepresentative.τ₁ = 0 := by
    have hrel := (ShortComplex.endpointHomotopyQuotient_map_eq_iff LiftedC
      (ComplexShape.down ℕ) liftedRepresentative (0 : liftedRow ⟶ liftedRow)).mp h
    simpa only [ShortComplex.zero_τ₁] using hrel.1
  have hz : (liftedRepresentative.τ₁.f 0).hom liftedLeftUnit = 0 := by
    rw [hleft]
    rfl
  have hv := congrArg ULift.down (lifted_left_unit_value.symm.trans hz)
  change (4 : ℤ) = 0 at hv
  norm_num at hv

/-- Actual universe lift from integer modules in universe zero to universe
one preserves the augmentation-fixed comparison class. Its mapped strict
representative has scalar-four and cross-one values on independently fixed
units, is not the identity, and is not in the zero strict-map class. The
class distinction uses the actual quotient endpoint relation and value four,
without a supplied faithfulness or nonzero-class assumption. -/
example : (liftedRepresentative.τ₁.f 0).hom liftedLeftUnit = ULift.up (4 : ℤ) ∧
    (liftedRepresentative.τ₂.f 0).hom liftedRawLeft = ULift.up ((4, 0) : ℤ × ℤ) ∧
    (liftedRepresentative.τ₂.f 0).hom liftedRawRight = ULift.up ((1, 1) : ℤ × ℤ) ∧
    liftedRepresentative.τ₂ ≠ 0 ∧
    liftedRepresentative.τ₂ ≠ 𝟙 liftedRow.X₂ ∧
    liftedComparisonClass ∈ ChainComplex.augmentedEndpointComparisonClasses
      liftedRow liftedRow (liftComplex.map ((ChainComplex.single₀ C).map four))
      (liftComplex.map (𝟙 right)) liftedAugmentation liftedPrescribedAugmentation ∧
    liftedComparisonClass ≠ zeroLiftedComparisonClass := by
  exact ⟨lifted_left_unit_value, lifted_middle_left_value, lifted_middle_right_value,
    liftedRepresentative_middle_nonzero, liftedRepresentative_middle_nonidentity,
    liftedComparisonClass_mem,
    liftedComparisonClass_nonzero⟩

end StrictProjectiveShortComplexComparisonTests
