/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.Injective.MapResolution
public import MathlibExt.CategoryTheory.Abelian.Injective.AugmentedExactComparisonExistence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Rational values of injective-resolution comparisons

The rational module is injective because its scalar ring is semisimple. Its native self
resolution is concentrated in degree zero. Explicit comparisons multiply by two and three;
composition, including transport of the resolved map, has value six on the unit.

The chosen comparison `descHom` is tested through its augmentation equation. An independently
constructed comparison supplied by `exists_augmentedExactComparison` has the prescribed value
six as well. Mapping the explicit comparisons through the identity functor exercises the
resolution-map composition law. No strict functoriality of the chosen descent is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace InjectiveResolutionComparisonRationalTests

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

private instance rationalModuleInjective : Module.Injective ℚ ℚ :=
  Module.injective_of_isSemisimpleRing ℚ ℚ

private instance rationalObjectInjective : CategoryTheory.Injective Q :=
  Module.injective_object_of_injective_module ℚ ℚ

private abbrev I : InjectiveResolution Q := InjectiveResolution.self Q
private abbrev Q₀ := ((CochainComplex.single₀ C).obj Q).X 0

private def multiply (r : ℚ) : Q ⟶ Q :=
  ModuleCat.ofHom (r • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private lemma multiply_apply (r x : ℚ) : (multiply r).hom x = r * x := rfl

private lemma multiply_two_three : multiply 2 ≫ multiply 3 = multiply 6 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℚ) * (2 * x) = 6 * x
  ring

private def comparison (r : ℚ) : InjectiveResolution.Hom I I (multiply r) where
  hom := (CochainComplex.single₀ C).map (multiply r)
  ι_f_zero_comp_hom_f_zero := by
    change (𝟙 Q₀) ≫ ((CochainComplex.single₀ C).map (multiply r)).f 0 =
      ((CochainComplex.single₀ C).map (multiply r)).f 0 ≫ 𝟙 Q₀
    exact (Category.id_comp _).trans (Category.comp_id _).symm

private lemma comparison_zero (r : ℚ) : (comparison r).hom.f 0 = multiply r := by
  change ((CochainComplex.single₀ C).map (multiply r)).f 0 = multiply r
  exact CochainComplex.single₀_map_f_zero (multiply r)

private lemma comparison_value {r : ℚ}
    (φ : InjectiveResolution.Hom I I (multiply r)) (x : ℚ) :
    (φ.hom.f 0).hom x = r * x := by
  have h := φ.ι_f_zero_comp_hom_f_zero
  let φ₀ : Q₀ ⟶ Q₀ := φ.hom.f 0
  change (𝟙 Q₀) ≫ φ₀ =
    ((CochainComplex.single₀ C).map (multiply r)).f 0 ≫ 𝟙 Q₀ at h
  have hm : φ₀ = ((CochainComplex.single₀ C).map (multiply r)).f 0 :=
    (Category.id_comp φ₀).symm.trans (h.trans (Category.comp_id _))
  have hr : φ₀ = multiply r := hm.trans (CochainComplex.single₀_map_f_zero (multiply r))
  exact (congrArg (fun f : Q ⟶ Q => f.hom x) hr).trans (multiply_apply r x)

private lemma comparison_unit {r : ℚ} (φ : InjectiveResolution.Hom I I (multiply r)) :
    (φ.hom.f 0).hom (1 : ℚ) = r :=
  (comparison_value φ 1).trans (mul_one r)

private lemma identity_unit :
    ((InjectiveResolution.Hom.id I).hom.f 0).hom (1 : ℚ) = (1 : ℚ) := by
  have h : (InjectiveResolution.Hom.id I).hom.f 0 = (𝟙 Q₀ : Q₀ ⟶ Q₀) := rfl
  exact (congrArg (fun f : Q₀ ⟶ Q₀ => f.hom (1 : ℚ)) h).trans
    (ModuleCat.id_apply Q₀ (1 : ℚ))

example : ((InjectiveResolution.Hom.id I).hom.f 0).hom (1 : ℚ) = (1 : ℚ) :=
  identity_unit

example : ((comparison 2).hom.f 0).hom (1 : ℚ) = (2 : ℚ) :=
  comparison_unit (comparison 2)

example : ((comparison 3).hom.f 0).hom (1 : ℚ) = (3 : ℚ) :=
  comparison_unit (comparison 3)

example : (comparison 2).hom ≠ (InjectiveResolution.Hom.id I).hom := by
  intro h
  have hx : (2 : ℚ) = 1 := (comparison_unit (comparison 2)).symm.trans
    ((congrArg (fun f : I.cocomplex ⟶ I.cocomplex => (f.f 0).hom (1 : ℚ)) h).trans
      identity_unit)
  exact (by norm_num : (2 : ℚ) ≠ 1) hx

example : (comparison 3).hom ≠ (InjectiveResolution.Hom.id I).hom := by
  intro h
  have hx : (3 : ℚ) = 1 := (comparison_unit (comparison 3)).symm.trans
    ((congrArg (fun f : I.cocomplex ⟶ I.cocomplex => (f.f 0).hom (1 : ℚ)) h).trans
      identity_unit)
  exact (by norm_num : (3 : ℚ) ≠ 1) hx

private abbrev productComparison : InjectiveResolution.Hom I I (multiply 6) :=
  ((comparison 2).comp (comparison 3)).cast multiply_two_three

example : (productComparison.hom.f 0).hom (1 : ℚ) = (6 : ℚ) :=
  comparison_unit productComparison

example : ((InjectiveResolution.descHom (multiply 2) I I).hom.f 0).hom (1 : ℚ) = (2 : ℚ) :=
  comparison_unit (InjectiveResolution.descHom (multiply 2) I I)

example : ∃ a : I.cocomplex ⟶ I.cocomplex,
    I.ι ≫ a = (CochainComplex.single₀ C).map (multiply 6) ≫ I.ι ∧
      (a.f 0).hom (1 : ℚ) = (6 : ℚ) := by
  obtain ⟨a, ha⟩ := exists_augmentedExactComparison I.ι I.ι I.exact₀
    (fun n => I.exact_succ n) (fun n => I.injective n) (multiply 6)
  let φ : InjectiveResolution.Hom I I (multiply 6) := {
    hom := a
    ι_f_zero_comp_hom_f_zero := HomologicalComplex.congr_hom ha 0
  }
  exact ⟨a, ha, comparison_unit φ⟩

private abbrev F : C ⥤ C := 𝟭 C
private abbrev mappedI := F.mapInjectiveResolution I

private lemma mapped_comparison_zero (r : ℚ) :
    (F.mapInjectiveResolutionHom (comparison r)).hom.f 0 = multiply r := by
  change ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (comparison r).hom).f 0 = _
  change F.map ((comparison r).hom.f 0) = multiply r
  rw [comparison_zero]
  rfl

private lemma mapped_base : F.map (multiply 2) ≫ F.map (multiply 3) = multiply 6 :=
  multiply_two_three

private abbrev mappedProduct : InjectiveResolution.Hom mappedI mappedI (multiply 6) :=
  ((F.mapInjectiveResolutionHom ((comparison 2).comp (comparison 3))).cast
    (F.map_comp (multiply 2) (multiply 3))).cast mapped_base

example : (mappedProduct.hom.f 0).hom (1 : ℚ) = (6 : ℚ) := by
  have h := F.mapInjectiveResolutionHom_comp (comparison 2) (comparison 3)
  have h₀ := congrArg
    (fun φ : InjectiveResolution.Hom mappedI mappedI
      (F.map (multiply 2) ≫ F.map (multiply 3)) => φ.hom.f 0) h
  change mappedProduct.hom.f 0 =
    (F.mapInjectiveResolutionHom (comparison 2)).hom.f 0 ≫
      (F.mapInjectiveResolutionHom (comparison 3)).hom.f 0 at h₀
  have heq : mappedProduct.hom.f 0 = multiply 6 := h₀.trans
    ((congrArg₂ (fun f g : Q ⟶ Q => f ≫ g)
      (mapped_comparison_zero 2) (mapped_comparison_zero 3)).trans multiply_two_three)
  exact (congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) heq).trans
    (by change (6 : ℚ) * 1 = 6; norm_num)

end InjectiveResolutionComparisonRationalTests

namespace InjectiveResolutionComparisonRationalTests

open scoped ZeroObject

/- The rational disk supplies homotopy uniqueness with a genuinely nonmonic zero augmentation.
Its identity and zero maps differ on the unit in degree zero. -/
private def diskObjects : ℕ → C
  | 0 => Q
  | 1 => Q
  | _ + 2 => 0

private def diskDifferential : (n : ℕ) → diskObjects n ⟶ diskObjects (n + 1)
  | 0 => 𝟙 Q
  | _ + 1 => 0

private abbrev disk : CochainComplex C ℕ :=
  CochainComplex.of diskObjects diskDifferential (by
    intro n
    cases n with
    | zero => exact CategoryTheory.Limits.comp_zero
    | succ n => exact CategoryTheory.Limits.zero_comp)

private lemma disk_d_zero : disk.d 0 1 = (𝟙 Q : Q ⟶ Q) := by
  change CochainComplex.of.d diskObjects diskDifferential 0 (0 + 1) = diskDifferential 0
  exact CochainComplex.of_d diskObjects diskDifferential (0 : ℕ)

private lemma disk_d_succ (n : ℕ) : disk.d (n + 1) (n + 2) = 0 := by
  change CochainComplex.of.d diskObjects diskDifferential (n + 1) ((n + 1) + 1) =
    diskDifferential (n + 1)
  exact CochainComplex.of_d diskObjects diskDifferential (n + 1)

private def diskAugmentation : (CochainComplex.single₀ C).obj Q ⟶ disk := 0

private lemma disk_augmentation_exact :
    (ShortComplex.mk (diskAugmentation.f 0) (disk.d 0 1)
      (by rw [diskAugmentation.comm 0 1, HomologicalComplex.single_obj_d,
        CategoryTheory.Limits.zero_comp])).Exact := by
  let S := ShortComplex.mk (diskAugmentation.f 0) (disk.d 0 1)
    (by rw [diskAugmentation.comm 0 1, HomologicalComplex.single_obj_d,
      CategoryTheory.Limits.zero_comp])
  have hf : S.f = 0 := rfl
  have hg : Mono S.g := by
    change Mono (disk.d 0 1)
    rw [disk_d_zero]
    change Mono (𝟙 (ModuleCat.of ℚ ℚ))
    exact (ModuleCat.mono_iff_injective (𝟙 (ModuleCat.of ℚ ℚ))).mpr (fun _ _ h => h)
  exact (S.exact_iff_mono hf).mpr hg

private lemma disk_rows_exact (n : ℕ) :
    (ShortComplex.mk (disk.d n (n + 1)) (disk.d (n + 1) (n + 2))
      (disk.d_comp_d n (n + 1) (n + 2))).Exact := by
  cases n with
  | zero =>
      let S := ShortComplex.mk (disk.d 0 1) (disk.d 1 2) (disk.d_comp_d 0 1 2)
      have hg : S.g = 0 := disk_d_succ 0
      have hf : Epi S.f := by
        change Epi (disk.d 0 1)
        rw [disk_d_zero]
        change Epi (𝟙 (ModuleCat.of ℚ ℚ))
        exact (ModuleCat.epi_iff_surjective (𝟙 (ModuleCat.of ℚ ℚ))).mpr (fun x => ⟨x, rfl⟩)
      exact (S.exact_iff_epi hg).mpr hf
  | succ n =>
      let S := ShortComplex.mk (disk.d (n + 1) (n + 2)) (disk.d (n + 2) (n + 3))
        (disk.d_comp_d (n + 1) (n + 2) (n + 3))
      have hf : S.f = 0 := disk_d_succ n
      have hg : Mono S.g := by
        change Mono (disk.d (n + 2) (n + 3))
        rw [disk_d_succ (n + 1)]
        change Mono (0 : (0 : C) ⟶ (0 : C))
        infer_instance
      exact (S.exact_iff_mono hf).mpr hg

private lemma disk_target_injective (n : ℕ) : Injective (disk.X n) := by
  cases n with
  | zero =>
      change Injective Q
      infer_instance
  | succ n =>
      cases n with
      | zero =>
          change Injective Q
          infer_instance
      | succ n =>
          change Injective (0 : C)
          exact CategoryTheory.Limits.IsZero.injective (CategoryTheory.Limits.isZero_zero C)

example : (𝟙 disk : disk ⟶ disk) ≠ 0 ∧ Nonempty (Homotopy (𝟙 disk) 0) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h₀ := congrArg (fun f : disk ⟶ disk => f.f 0) h
    have hx := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h₀
    change (1 : ℚ) = 0 at hx
    exact one_ne_zero hx
  · exact ⟨augmentedExactComparisonHomotopy diskAugmentation disk_augmentation_exact
      disk_rows_exact disk_target_injective (𝟙 disk) 0 (by simp [diskAugmentation])⟩

end InjectiveResolutionComparisonRationalTests
