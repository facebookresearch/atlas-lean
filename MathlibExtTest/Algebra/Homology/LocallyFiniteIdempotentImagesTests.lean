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

private lemma projection_comp (i j : ℕ) :
    (projection j).comp (projection i) = if i = j then projection i else 0 := by
  apply LinearMap.ext
  intro z
  by_cases hi₀ : i = 0 <;> by_cases hi₁ : i = 1 <;>
    by_cases hj₀ : j = 0 <;> by_cases hj₁ : j = 1 <;>
    simp_all [projection, p₀, p₁, LinearMap.comp_apply, eq_comm] <;> rfl

private lemma e_value (j n : ℕ) (v : ℤ × ℤ) :
    ((e j).f n).hom v = projection j v :=
  congrArg (fun f : Z₂ ⟶ Z₂ => f.hom v) (e_component j n)

private lemma orthogonal (i j : ℕ) :
    e i ≫ e j = if i = j then e i else 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  have hm : ModuleCat.ofHom (projection i) ≫ ModuleCat.ofHom (projection j) =
      ModuleCat.ofHom (if i = j then projection i else 0) :=
    (ModuleCat.ofHom_comp (projection i) (projection j)).symm.trans
      (congrArg (fun f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) => ModuleCat.ofHom f) (projection_comp i j))
  have hc : (e i ≫ e j).f n = (e i).f n ≫ (e j).f n := rfl
  have hh := hc.trans
    ((congrArg₂ (fun f g : Z₂ ⟶ Z₂ => f ≫ g) (e_component i n) (e_component j n)).trans hm)
  by_cases hij : i = j
  · rw [if_pos hij] at hh ⊢
    exact hh.trans (e_component i n).symm
  · rw [if_neg hij] at hh ⊢
    exact hh

private abbrev bound : ℕ → ℕ := fun _ => 1

private lemma support (n j : ℕ) (hj : 1 < j) : (e j).f n = 0 := by
  have hj₀ : j ≠ 0 := by omega
  have hj₁ : j ≠ 1 := by omega
  have hp : projection j = 0 := by simp [projection, hj₀, hj₁]
  have hm : ModuleCat.ofHom (projection j) = (0 : Z₂ ⟶ Z₂) :=
    (congrArg (fun f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) => ModuleCat.ofHom f) hp).trans rfl
  exact (e_component j n).trans hm

private lemma complete (n : ℕ) :
    (∑ j : Fin 2, (e j.val).f n) = 𝟙 (K.X n) := by
  have hp : projection 0 + projection 1 = LinearMap.id := by
    apply LinearMap.ext
    intro z
    simp [projection, p₀, p₁]
  have hm : ModuleCat.ofHom (projection 0) + ModuleCat.ofHom (projection 1) = 𝟙 Z₂ := by
    apply ModuleCat.hom_ext
    exact (ModuleCat.hom_add _ _).trans
      ((congrArg₂ (fun f g : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) => f + g)
        (ModuleCat.hom_ofHom (projection 0)) (ModuleCat.hom_ofHom (projection 1))).trans hp)
  rw [Fin.sum_univ_two]
  exact (congrArg₂ (fun f g : Z₂ ⟶ Z₂ => f + g)
    (e_component 0 n) (e_component 1 n)).trans hm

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
  have hm : (factor j).f 0 ≫ (Sigma.ι F j).f 0 ≫ complexIso.hom.f 0 = (e j).f 0 :=
    HomologicalComplex.congr_hom h 0
  have hv := ConcreteCategory.congr_hom hm v
  have heval : ((factor j).f 0 ≫ (Sigma.ι F j).f 0 ≫ complexIso.hom.f 0).hom v =
      (complexIso.hom.f 0).hom (((Sigma.ι F j).f 0).hom (((factor j).f 0).hom v)) :=
    (ModuleCat.comp_apply ((factor j).f 0) ((Sigma.ι F j).f 0 ≫ complexIso.hom.f 0) v).trans
      (ModuleCat.comp_apply ((Sigma.ι F j).f 0) (complexIso.hom.f 0) (((factor j).f 0).hom v))
  exact heval.symm.trans hv

private abbrev termIso : (∐ (fun j : ℕ => (F j).X 0)) ≅ Z₂ :=
  finiteSplitCoproductIso (fun j : ℕ => (F j).X 0)
    (fun j => (inclusion j).f 0) (fun j => (factor j).f 0) 1
    (fun j => by exact HomologicalComplex.congr_hom (split j) 0)
    (fun j k hjk => by exact HomologicalComplex.congr_hom (cross j k hjk) 0)
    (factor_support 0) (projector_sum 0)

private lemma zero_d (i j : ℕ) : K.d i j = 0 := rfl
private abbrev coordinate : K.homology 0 ≅ Z₂ := zeroDifferentialHomologyIso K 0 zero_d
private def classOf (v : ℤ × ℤ) : K.homology 0 :=
  (zeroDifferentialClassMap K 0 zero_d).hom v

private lemma class_coordinate (v : ℤ × ℤ) : coordinate.hom.hom (classOf v) = v := by
  have hm : zeroDifferentialClassMap K 0 zero_d ≫ coordinate.hom = 𝟙 Z₂ :=
    zeroDifferentialClassMap_homologyIso K 0 zero_d
  have h := ConcreteCategory.congr_hom hm v
  exact (ModuleCat.comp_apply (zeroDifferentialClassMap K 0 zero_d) coordinate.hom v).symm.trans h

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
  have hv := ConcreteCategory.congr_hom h (classOf v)
  have heval : (homologyMap (factor j) 0 ≫ Sigma.ι H j ≫ homologyIso.hom).hom (classOf v) =
      homologyIso.hom.hom ((Sigma.ι H j).hom ((homologyMap (factor j) 0).hom (classOf v))) :=
    (ModuleCat.comp_apply (homologyMap (factor j) 0) (Sigma.ι H j ≫ homologyIso.hom)
      (classOf v)).trans
        (ModuleCat.comp_apply (Sigma.ι H j) homologyIso.hom
          ((homologyMap (factor j) 0).hom (classOf v)))
  have hh := congrArg coordinate.hom.hom (heval.symm.trans hv)
  have hn : homologyMap (e j) 0 ≫ coordinate.hom = coordinate.hom ≫ (e j).f 0 :=
    zeroDifferentialHomologyIso_naturality (e j) 0 zero_d zero_d
  have hnval := ConcreteCategory.congr_hom hn (classOf v)
  have hleft := ModuleCat.comp_apply (homologyMap (e j) 0) coordinate.hom (classOf v)
  have hright := ModuleCat.comp_apply coordinate.hom ((e j).f 0) (classOf v)
  have hc : coordinate.hom.hom ((homologyMap (e j) 0).hom (classOf v)) = ((e j).f 0).hom v :=
    hleft.symm.trans (hnval.trans (hright.trans
      (congrArg ((e j).f 0).hom (class_coordinate v))))
  exact hh.trans hc

example : (complexIso.hom.f 0).hom
    (((Sigma.ι F 0).f 0).hom (((factor 0).f 0).hom (2, 3))) = (2, 0) :=
  (complex_value 0 (2, 3)).trans ((e_value 0 0 (2, 3)).trans (by rfl))

example : (imageIso.hom.f 0).hom
    (((Sigma.ι F 1).f 0).hom (((factor 1).f 0).hom (2, 3))) = (0, 3) :=
  (complex_value 1 (2, 3)).trans ((e_value 1 0 (2, 3)).trans (by rfl))

example : termIso.hom.hom
    ((Sigma.ι (fun j : ℕ => (F j).X 0) 1).hom (((factor 1).f 0).hom (2, 3))) = (0, 3) := by
  have h : (factor 1).f 0 ≫ Sigma.ι (fun j : ℕ => (F j).X 0) 1 ≫ termIso.hom =
      (e 1).f 0 := by
    change (factor 1).f 0 ≫ Sigma.ι (fun j : ℕ => (F j).X 0) 1 ≫
      Sigma.desc (fun j => (inclusion j).f 0) = (e 1).f 0
    rw [Sigma.ι_comp_desc]
    exact HomologicalComplex.congr_hom (image.fac (e 1)) 0
  have hv := ConcreteCategory.congr_hom h ((2, 3) : ℤ × ℤ)
  have heval := (ModuleCat.comp_apply ((factor 1).f 0)
    (Sigma.ι (fun j : ℕ => (F j).X 0) 1 ≫ termIso.hom) ((2, 3) : ℤ × ℤ)).trans
      (ModuleCat.comp_apply (Sigma.ι (fun j : ℕ => (F j).X 0) 1) termIso.hom
        (((factor 1).f 0).hom ((2, 3) : ℤ × ℤ)))
  exact heval.symm.trans (hv.trans (e_value 1 0 (2, 3)))

example : coordinate.hom.hom
    (homologyIso.hom.hom ((Sigma.ι H 0).hom ((homologyMap (factor 0) 0).hom (classOf (2, 3)))))
      = (2, 0) :=
  (homology_value 0 (2, 3)).trans ((e_value 0 0 (2, 3)).trans (by rfl))

example : coordinate.hom.hom
    (imageHomologyIso.hom.hom
      ((Sigma.ι H 1).hom ((homologyMap (factor 1) 0).hom (classOf (2, 3))))) = (0, 3) :=
  (homology_value 1 (2, 3)).trans ((e_value 1 0 (2, 3)).trans (by rfl))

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
