/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveTailCocycles
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveZeroDifferentialClasses
public import MathlibExt.RepresentationTheory.Homological.FiniteCyclicResolutionCoordinates
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicTrivialCoefficients

/-!
# Yoneda multiplication by the cyclic period class

The identity maps between terms two places apart in the cyclic projective
resolution form a degree-two cocycle. Its Ext class acts on every
resolution cocycle by shifting the same representing map two terms.

For a trivial coefficient representation killed by the group order, both
Hom differentials vanish. Evaluation at the free group-ring generator
then gives a linear reader for every positive Ext group. The period class
acts as the identity on its coefficient, and coefficient maps retain their
original linear action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

universe u w

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
  (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- The two-place tail shift commutes with the alternating cyclic differentials. -/
theorem resolution_d_two_places (n : ℕ) :
    (resolution k g hg).complex.d (2 + (n + 1)) (2 + n) =
      (resolution k g hg).complex.d (n + 1) n := by
  simp [resolution, chainComplexFunctor, HomologicalComplex.alternatingConst, Nat.even_add]

/-- Identity maps two terms apart form the period-two cocycle of the cyclic resolution. -/
def cyclicPeriodCocycle :
    Cocycle (resolution k g hg).cochainComplex (resolution k g hg).cochainComplex 2 :=
  ProjectiveResolution.twoTailCocycle (resolution k g hg) (resolution k g hg)
    (fun _ => 𝟙 (leftRegular k G)) (by
      intro n
      simp only [Category.comp_id, Category.id_comp]
      exact resolution_d_two_places g hg n)

variable [HasExt.{w} (Rep k G)]

/-- The cyclic degree-two Ext class represented by the two-place identity lift. -/
def cyclicPeriodClass : Ext.{w} (trivial k G k) (trivial k G k) 2 :=
  Ext.projectiveYonedaReader (resolution k g hg) (resolution k g hg) 2
    (CohomologyClass.mk (cyclicPeriodCocycle g hg))

/-- Multiplication by the period class shifts the original representing map two terms. -/
theorem cyclicPeriodClass_comp_extMk {A : Rep k G} (n : ℕ)
    (f : (resolution k g hg).complex.X n ⟶ A)
    (hf : (resolution k g hg).complex.d (n + 1) n ≫ f = 0) :
    (cyclicPeriodClass g hg).comp ((resolution k g hg).extMk f (n + 1) rfl hf) rfl =
      (resolution k g hg).extMk f (2 + n + 1) rfl (by
        have h := Ext.projectiveProductComponent_cycle (resolution k g hg)
          (resolution k g hg) 2 n (cyclicPeriodCocycle g hg) f hf
        simpa only [cyclicPeriodCocycle,
          ProjectiveResolution.projectiveProductComponent_twoTailCocycle,
          Category.id_comp] using h) := by
  unfold cyclicPeriodClass
  rw [Ext.projectiveYonedaReader_comp_extMk]
  simp only [cyclicPeriodCocycle,
    ProjectiveResolution.projectiveProductComponent_twoTailCocycle, Category.id_comp]

private theorem trivial_norm_zero (A : Rep k G) [A.IsTrivial]
    (hkill : ∀ a : A, (Fintype.card G : ℕ) • a = 0) : A.norm.asHom = 0 := by
  ext a
  change (∑ h : G, A.ρ h a) = 0
  simp only [Representation.isTrivial_apply, Finset.sum_const, Finset.card_univ]
  exact hkill a

private theorem trivial_generator_identity (A : Rep k G) [A.IsTrivial] :
    applyAsHom A g = 𝟙 A := by
  ext a
  simp [applyAsHom, Representation.isTrivial_apply]

/-- On trivial order-torsion coefficients, every Hom differential of the cyclic resolution is zero. -/
theorem resolution_d_comp_zero_of_trivial_torsion (A : Rep k G) [A.IsTrivial]
    (hkill : ∀ a : A, (Fintype.card G : ℕ) • a = 0)
    (n : ℕ) (f : (resolution k g hg).complex.X n ⟶ A) :
    (resolution k g hg).complex.d (n + 1) n ≫ f = 0 := by
  by_cases hn : Even (n + 1)
  · have hnorm : (leftRegular k G).norm.asHom ≫ f = 0 := by
      rw [← norm_comm f, trivial_norm_zero A hkill, comp_zero]
    simpa [resolution, chainComplexFunctor, HomologicalComplex.alternatingConst, hn] using hnorm
  · have hdiff : (applyAsHom (leftRegular k G) g - 𝟙 _) ≫ f = 0 := by
      rw [Preadditive.sub_comp, applyAsHom_comm f g, trivial_generator_identity g A,
        Category.comp_id, Category.id_comp, sub_self]
    simpa [resolution, chainComplexFunctor, HomologicalComplex.alternatingConst, hn] using hdiff

/-- Free-generator evaluation computes positive Ext for trivial order-torsion coefficients. -/
def torsionCoefficientExtEquiv (A : Rep k G) [A.IsTrivial]
    (hkill : ∀ a : A, (Fintype.card G : ℕ) • a = 0) (n : ℕ) :
    A ≃ₗ[k] Ext.{w} (trivial k G k) A (n + 1) :=
  (leftRegularHomEquiv A).symm.trans
    (ProjectiveResolution.zeroDifferentialExtLinearEquiv (R := k) (resolution k g hg) n
      (resolution_d_comp_zero_of_trivial_torsion g hg A hkill (n + 1))
      (resolution_d_comp_zero_of_trivial_torsion g hg A hkill n))

/-- The positive Ext class is formed from the original free-generator cocycle. -/
@[simp]
theorem torsionCoefficientExtEquiv_apply (A : Rep k G) [A.IsTrivial]
    (hkill : ∀ a : A, (Fintype.card G : ℕ) • a = 0) (n : ℕ) (a : A) :
    torsionCoefficientExtEquiv g hg A hkill n a =
      (resolution k g hg).extMk ((leftRegularHomEquiv A).symm a) (n + 2) (by omega)
        (resolution_d_comp_zero_of_trivial_torsion g hg A hkill (n + 1) _) := rfl

/-- The degree-two period class preserves the read coefficient in every positive degree. -/
theorem cyclicPeriodClass_comp_torsionCoefficient (A : Rep k G) [A.IsTrivial]
    (hkill : ∀ a : A, (Fintype.card G : ℕ) • a = 0) (n : ℕ) (a : A) :
    (cyclicPeriodClass g hg).comp (torsionCoefficientExtEquiv g hg A hkill n a) rfl =
      torsionCoefficientExtEquiv g hg A hkill (2 + n) a := by
  rw [torsionCoefficientExtEquiv_apply, cyclicPeriodClass_comp_extMk,
    torsionCoefficientExtEquiv_apply]

/-- Coefficient morphisms act on the free-generator Ext reader by their original maps. -/
theorem torsionCoefficientExtEquiv_coefficient {A B : Rep k G} [A.IsTrivial] [B.IsTrivial]
    (hA : ∀ a : A, (Fintype.card G : ℕ) • a = 0)
    (hB : ∀ b : B, (Fintype.card G : ℕ) • b = 0)
    (n : ℕ) (a : A) (f : A ⟶ B) :
    (torsionCoefficientExtEquiv g hg A hA n a).comp (Ext.mk₀ f) (add_zero _) =
      torsionCoefficientExtEquiv g hg B hB n (f.hom a) := by
  have hcomp : (leftRegularHomEquiv A).symm a ≫ f =
      (leftRegularHomEquiv B).symm (f.hom a) := by
    apply (leftRegularHomEquiv B).injective
    rw [LinearEquiv.apply_symm_apply]
    change f.hom (((leftRegularHomEquiv A).symm a).hom (Finsupp.single 1 1)) = f.hom a
    rw [leftRegularHomEquiv_symm_single]
    simp
  rw [torsionCoefficientExtEquiv_apply, ProjectiveResolution.extMk_comp_mk₀,
    hcomp, torsionCoefficientExtEquiv_apply]

/-- The coefficient reader square holds for arbitrary Ext classes, not only specified representatives. -/
theorem torsionCoefficientExtEquiv_symm_coefficient {A B : Rep k G} [A.IsTrivial] [B.IsTrivial]
    (hA : ∀ a : A, (Fintype.card G : ℕ) • a = 0)
    (hB : ∀ b : B, (Fintype.card G : ℕ) • b = 0)
    (n : ℕ) (a : Ext.{w} (trivial k G k) A (n + 1)) (f : A ⟶ B) :
    (torsionCoefficientExtEquiv g hg B hB n).symm (a.comp (Ext.mk₀ f) (add_zero _)) =
      f.hom ((torsionCoefficientExtEquiv g hg A hA n).symm a) := by
  apply (torsionCoefficientExtEquiv g hg B hB n).injective
  simp only [LinearEquiv.apply_symm_apply]
  rw [← torsionCoefficientExtEquiv_coefficient g hg hA hB,
    LinearEquiv.apply_symm_apply]

end Rep.FiniteCyclicGroup
