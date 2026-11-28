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
    change (𝟙 Q) ≫ ((CochainComplex.single₀ C).map (multiply r)).f 0 =
      ((CochainComplex.single₀ C).map (multiply r)).f 0 ≫ 𝟙 Q
    simp only [Category.id_comp, Category.comp_id]

private lemma comparison_zero (r : ℚ) : (comparison r).hom.f 0 = multiply r := by
  change ((CochainComplex.single₀ C).map (multiply r)).f 0 = multiply r
  exact CochainComplex.single₀_map_f_zero (multiply r)

private lemma comparison_value {r : ℚ}
    (φ : InjectiveResolution.Hom I I (multiply r)) (x : ℚ) :
    (φ.hom.f 0).hom x = r * x := by
  have h := φ.ι_f_zero_comp_hom_f_zero
  change (𝟙 Q) ≫ φ.hom.f 0 =
    ((CochainComplex.single₀ C).map (multiply r)).f 0 ≫ 𝟙 Q at h
  rw [Category.id_comp, Category.comp_id, CochainComplex.single₀_map_f_zero] at h
  exact (congrArg (fun f : Q ⟶ Q => f.hom x) h).trans (multiply_apply r x)

private lemma comparison_unit {r : ℚ} (φ : InjectiveResolution.Hom I I (multiply r)) :
    (φ.hom.f 0).hom (1 : ℚ) = r :=
  (comparison_value φ 1).trans (mul_one r)

example : ((InjectiveResolution.Hom.id I).hom.f 0).hom (1 : ℚ) = 1 := by
  change (𝟙 Q).hom (1 : ℚ) = (1 : ℚ)
  rfl

example : ((comparison 2).hom.f 0).hom (1 : ℚ) = 2 :=
  comparison_unit (comparison 2)

example : ((comparison 3).hom.f 0).hom (1 : ℚ) = 3 :=
  comparison_unit (comparison 3)

example : (comparison 2).hom ≠ (InjectiveResolution.Hom.id I).hom := by
  intro h
  have hx := (comparison_unit (comparison 2)).symm.trans
    ((congrArg (fun f : I.cocomplex ⟶ I.cocomplex => (f.f 0).hom (1 : ℚ)) h).trans
      (by rfl : ((InjectiveResolution.Hom.id I).hom.f 0).hom (1 : ℚ) = 1))
  norm_num at hx

example : (comparison 3).hom ≠ (InjectiveResolution.Hom.id I).hom := by
  intro h
  have hx := (comparison_unit (comparison 3)).symm.trans
    ((congrArg (fun f : I.cocomplex ⟶ I.cocomplex => (f.f 0).hom (1 : ℚ)) h).trans
      (by rfl : ((InjectiveResolution.Hom.id I).hom.f 0).hom (1 : ℚ) = 1))
  norm_num at hx

private abbrev productComparison : InjectiveResolution.Hom I I (multiply 6) :=
  ((comparison 2).comp (comparison 3)).cast multiply_two_three

example : (productComparison.hom.f 0).hom (1 : ℚ) = 6 :=
  comparison_unit productComparison

example : ((InjectiveResolution.descHom (multiply 2) I I).hom.f 0).hom (1 : ℚ) = 2 :=
  comparison_unit (InjectiveResolution.descHom (multiply 2) I I)

example : ∃ a : I.cocomplex ⟶ I.cocomplex,
    I.ι ≫ a = (CochainComplex.single₀ C).map (multiply 6) ≫ I.ι ∧
      (a.f 0).hom (1 : ℚ) = 6 := by
  obtain ⟨a, ha⟩ := exists_augmentedExactComparison I.ι I.ι I.exact₀
    (fun n => I.exact_succ n) (fun n => I.injective n) (multiply 6)
  have h₀ := HomologicalComplex.congr_hom ha 0
  change (𝟙 Q) ≫ a.f 0 =
    ((CochainComplex.single₀ C).map (multiply 6)).f 0 ≫ 𝟙 Q at h₀
  rw [Category.id_comp, Category.comp_id, CochainComplex.single₀_map_f_zero] at h₀
  refine ⟨a, ha, ?_⟩
  exact (congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h₀).trans
    (by change (6 : ℚ) * 1 = 6; norm_num)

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

example : (mappedProduct.hom.f 0).hom (1 : ℚ) = 6 := by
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
