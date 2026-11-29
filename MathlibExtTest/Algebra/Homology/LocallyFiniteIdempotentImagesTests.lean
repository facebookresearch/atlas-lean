/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.LocallyFiniteIdempotentImages
public import MathlibExt.Algebra.Homology.HomologyMapComponent
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Countable image decompositions of an unbounded split complex

Every degree contains ℤ×ℤ and has zero differential. The two coordinate
projectors form an orthogonal idempotent family, with all further
projectors zero. The complex, term and homology coproduct comparisons
recover the nonzero coordinates two and three from their actual image
factors. Short-complex maps with distinct endpoints also exercise the
middle-component homology law.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped BigOperators

namespace LocallyFiniteIdempotentImagesTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z₂ : C := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev K : ChainComplex C ℕ :=
  (zeroDifferentialFunctor (C := C) (ComplexShape.down ℕ)).obj (fun _ => Z₂)

private def p₀ : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearMap.fst ℤ ℤ ℤ).prod 0
private def p₁ : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod
  (LinearMap.snd ℤ ℤ ℤ)
private def projection (j : ℕ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  if j = 0 then p₀ else if j = 1 then p₁ else 0

private def e (j : ℕ) : K ⟶ K :=
  (zeroDifferentialFunctor (C := C) (ComplexShape.down ℕ)).map
    (fun _ => ModuleCat.ofHom (projection j))

private lemma e_component (j n : ℕ) : (e j).f n = ModuleCat.ofHom (projection j) := rfl

private lemma orthogonal (i j : ℕ) :
    e i ≫ e j = if i = j then e i else 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  by_cases hi₀ : i = 0 <;> by_cases hi₁ : i = 1 <;>
    by_cases hj₀ : j = 0 <;> by_cases hj₁ : j = 1 <;>
    simp_all [e, projection, p₀, p₁, ModuleCat.hom_comp, LinearMap.comp_apply]

private abbrev bound : ℕ → ℕ := fun _ => 1

private lemma support (n j : ℕ) (hj : 1 < j) : (e j).f n = 0 := by
  have hj₀ : j ≠ 0 := by omega
  have hj₁ : j ≠ 1 := by omega
  rw [e_component]
  simp [projection, hj₀, hj₁]

private lemma complete (n : ℕ) :
    (∑ j : Fin 2, (e j.val).f n) = 𝟙 (K.X n) := by
  rw [Fin.sum_univ_two, e_component, e_component]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp [projection, p₀, p₁, ModuleCat.hom_add, ModuleCat.hom_id]

private abbrev F (j : ℕ) := image (e j)
private abbrev inclusion (j : ℕ) : F j ⟶ K := image.ι (e j)
private abbrev factor (j : ℕ) : K ⟶ F j := factorThruImage (e j)

private lemma split (j : ℕ) : inclusion j ≫ factor j = 𝟙 (F j) :=
  idempotentImage_split K e orthogonal j

private lemma cross (j k : ℕ) (hjk : j ≠ k) : inclusion j ≫ factor k = 0 :=
  idempotentImage_cross K e orthogonal j k hjk

private lemma factor_support (n j : ℕ) (hj : 1 < j) : (factor j).f n = 0 :=
  idempotentImage_factor_support K e bound support n j hj

private lemma projector_sum (n : ℕ) :
    (∑ j : Fin 2, (factor j.val).f n ≫ (inclusion j.val).f n) = 𝟙 (K.X n) :=
  idempotentImage_projector_sum K e bound complete n

private abbrev complexIso : (∐ F) ≅ K :=
  locallyFiniteSplitComplexCoproductIso K F inclusion factor split cross bound
    factor_support projector_sum

private abbrev imageIso : (∐ F) ≅ K :=
  locallyFiniteIdempotentImageComplexIso K e orthogonal bound support complete

private lemma complex_value (j : ℕ) (v : ℤ × ℤ) :
    (complexIso.hom.f 0).hom
      (((Sigma.ι F j).f 0).hom (((factor j).f 0).hom v)) = ((e j).f 0).hom v := by
  have h : factor j ≫ Sigma.ι F j ≫ complexIso.hom = e j := by
    change factor j ≫ Sigma.ι F j ≫ Sigma.desc inclusion = e j
    rw [Sigma.ι_comp_desc]
    exact image.fac (e j)
  have hv := congrArg (fun f : K ⟶ K => (f.f 0).hom v) h
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using hv

private abbrev termIso : (∐ (fun j : ℕ => (F j).X 0)) ≅ Z₂ :=
  finiteSplitCoproductIso (fun j : ℕ => (F j).X 0)
    (fun j => (inclusion j).f 0) (fun j => (factor j).f 0) 1
    (fun j => by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        HomologicalComplex.congr_hom (split j) 0)
    (fun j k hjk => by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom (cross j k hjk) 0)
    (factor_support 0) (projector_sum 0)

private lemma zero_d (i j : ℕ) : K.d i j = 0 := rfl
private abbrev coordinate : K.homology 0 ≅ Z₂ := zeroDifferentialHomologyIso K 0 zero_d
private def classOf (v : ℤ × ℤ) : K.homology 0 :=
  (zeroDifferentialClassMap K 0 zero_d).hom v

private lemma class_coordinate (v : ℤ × ℤ) : coordinate.hom.hom (classOf v) = v := by
  have h := congrArg (fun f : Z₂ ⟶ Z₂ => f.hom v)
    (zeroDifferentialClassMap_homologyIso K 0 zero_d)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

private abbrev H (j : ℕ) := (F j).homology 0
private abbrev homologyIso : (∐ H) ≅ K.homology 0 :=
  finiteSplitHomologyCoproductIso K F inclusion factor split cross 0 1
    (factor_support 0) (projector_sum 0)
private abbrev imageHomologyIso : (∐ H) ≅ K.homology 0 :=
  locallyFiniteIdempotentImageHomologyIso K e orthogonal bound support complete 0

private lemma homology_value (j : ℕ) (v : ℤ × ℤ) :
    coordinate.hom.hom
      (homologyIso.hom.hom
        ((Sigma.ι H j).hom ((homologyMap (factor j) 0).hom (classOf v)))) =
      ((e j).f 0).hom v := by
  have h : homologyMap (factor j) 0 ≫ Sigma.ι H j ≫ homologyIso.hom =
      homologyMap (e j) 0 := by
    change homologyMap (factor j) 0 ≫ Sigma.ι H j ≫
      Sigma.desc (fun k => homologyMap (inclusion k) 0) = homologyMap (e j) 0
    rw [Sigma.ι_comp_desc, ← homologyMap_comp, image.fac]
  have hv := congrArg
    (fun f : K.homology 0 ⟶ K.homology 0 => coordinate.hom.hom (f.hom (classOf v))) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hv
  have hn := congrArg (fun f : K.homology 0 ⟶ Z₂ => f.hom (classOf v))
    (zeroDifferentialHomologyIso_naturality (e j) 0 zero_d zero_d)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  rw [class_coordinate] at hn
  exact hv.trans hn

example : (complexIso.hom.f 0).hom
    (((Sigma.ι F 0).f 0).hom (((factor 0).f 0).hom (2, 3))) = (2, 0) :=
  complex_value 0 (2, 3)

example : (imageIso.hom.f 0).hom
    (((Sigma.ι F 1).f 0).hom (((factor 1).f 0).hom (2, 3))) = (0, 3) :=
  complex_value 1 (2, 3)

example : termIso.hom.hom
    ((Sigma.ι (fun j : ℕ => (F j).X 0) 1).hom (((factor 1).f 0).hom (2, 3))) = (0, 3) := by
  have h : (factor 1).f 0 ≫ Sigma.ι (fun j : ℕ => (F j).X 0) 1 ≫ termIso.hom =
      (e 1).f 0 := by
    change (factor 1).f 0 ≫ Sigma.ι (fun j : ℕ => (F j).X 0) 1 ≫
      Sigma.desc (fun j => (inclusion j).f 0) = (e 1).f 0
    rw [Sigma.ι_comp_desc]
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom (image.fac (e 1)) 0
  have hv := congrArg (fun f : Z₂ ⟶ Z₂ => f.hom (2, 3)) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hv

example : coordinate.hom.hom
    (homologyIso.hom.hom ((Sigma.ι H 0).hom ((homologyMap (factor 0) 0).hom (classOf (2, 3)))))
      = (2, 0) :=
  homology_value 0 (2, 3)

example : coordinate.hom.hom
    (imageHomologyIso.hom.hom
      ((Sigma.ι H 1).hom ((homologyMap (factor 1) 0).hom (classOf (2, 3))))) = (0, 3) :=
  homology_value 1 (2, 3)

private abbrev S : ShortComplex C := ShortComplex.mk (0 : Z₂ ⟶ Z₂) (0 : Z₂ ⟶ Z₂) (by simp)
private def f : S ⟶ S where
  τ₁ := (2 : ℕ) • 𝟙 Z₂
  τ₂ := 𝟙 Z₂
  τ₃ := (3 : ℕ) • 𝟙 Z₂
  comm₁₂ := by simp
  comm₂₃ := by simp
private def g : S ⟶ S where
  τ₁ := (4 : ℕ) • 𝟙 Z₂
  τ₂ := 𝟙 Z₂
  τ₃ := (5 : ℕ) • 𝟙 Z₂
  comm₁₂ := by simp
  comm₂₃ := by simp

example : CategoryTheory.ShortComplex.homologyMap f = CategoryTheory.ShortComplex.homologyMap g :=
  CategoryTheory.ShortComplex.homologyMap_eq_of_middle f g rfl

example : f ≠ g := by
  intro h
  have hv := congrArg (fun t : S ⟶ S => t.τ₁.hom (1, 0)) h
  change ((2, 0) : ℤ × ℤ) = (4, 0) at hv
  have hc := congrArg Prod.fst hv
  norm_num at hc

end LocallyFiniteIdempotentImagesTests
