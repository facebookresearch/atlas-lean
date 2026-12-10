/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveDerivedComparison
public import Mathlib.Algebra.Lie.Abelian

/-!
# Exterior Hom and Ext for abelian Lie algebras with trivial coefficients

For an abelian Lie algebra and a left enveloping coefficient module whose
generators act as zero, the actual native exterior cochain differential is
zero in every degree. The bracket-and-action formula proves this directly
on decomposable exterior inputs. No rank or freeness argument is used.

The native zero-map homology data therefore identify cohomology with the
actual exterior Hom term. If the Lie module is projective, the proved
enveloping comparisons identify that exterior Hom term with linear Ext,
derived-category Ext and right-derived linear Hom. Coefficients remain
arbitrary in an independent universe.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [IsLieAbelian L]
  (M : ModuleCat.{w} (UniversalEnvelopingAlgebra R L))

private theorem exterior_ιMulti_zeroHead (n : ℕ) (v : Fin n → L) :
    exteriorPower.ιMulti R (n + 1) (Matrix.vecCons 0 v) = 0 := by
  apply Subtype.ext
  simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]

/-- Every actual bracket boundary of an abelian Lie algebra is zero. -/
theorem bracketBoundary_eq_zero_of_abelian (n : ℕ) (v : Fin (n + 1) → L) :
    bracketBoundary R L n v = 0 := by
  have hb (x y : L) : ⁅x, y⁆ = 0 := (inferInstance : IsLieAbelian L).trivial x y
  cases n with
  | zero => rfl
  | succ n =>
      simp only [bracketBoundary, hb, exterior_ιMulti_zeroHead,
        smul_zero, Finset.sum_const_zero]

variable (hAction : ∀ (x : L) (m : M), UniversalEnvelopingAlgebra.ι R x • m = 0)

/-- The native exterior cochain differential vanishes when both the Lie
bracket and the generator action on coefficients are trivial. -/
theorem leftCochainDifferential_eq_zero_of_abelian (n : ℕ) :
    leftCochainDifferential R L M n = 0 := by
  apply LinearMap.ext
  intro f
  apply exteriorPower.linearMap_ext
  ext v
  rw [leftCochainDifferential_apply_bracketBoundary, bracketBoundary_eq_zero_of_abelian]
  simp only [map_zero, hAction, smul_zero, Finset.sum_const_zero, zero_add]

/-- All differentials of the existing native exterior cochain complex
vanish, including the shape-zero maps between nonadjacent degrees. -/
theorem leftCoefficientCochainComplex_d_eq_zero_of_abelian (i j : ℕ) :
    (leftCoefficientCochainComplex R L M).d i j = 0 := by
  by_cases hij : i + 1 = j
  · subst j
    rw [leftCoefficientCochainComplex_d_succ,
      leftCochainDifferential_eq_zero_of_abelian R L M hAction, ModuleCat.ofHom_zero]
  · exact (leftCoefficientCochainComplex R L M).shape i j hij

/-- Native homology of the actual zero-differential exterior complex is
its degree-`n` Hom module. This uses the existing short-complex zero-map
homology data, with no replacement complex or assumed comparison. -/
def leftCoefficientHomologyIsoHomOfAbelian (n : ℕ) :
    (leftCoefficientCochainComplex R L M).homology n ≅
      ModuleCat.of R ((⋀[R]^n L) →ₗ[R] M) := by
  let C := leftCoefficientCochainComplex R L M
  have hf : (C.sc n).f = 0 := by
    change C.d ((ComplexShape.up ℕ).prev n) n = 0
    exact leftCoefficientCochainComplex_d_eq_zero_of_abelian R L M hAction _ _
  have hg : (C.sc n).g = 0 := by
    change C.d n ((ComplexShape.up ℕ).next n) = 0
    exact leftCoefficientCochainComplex_d_eq_zero_of_abelian R L M hAction _ _
  exact (ShortComplex.LeftHomologyData.ofZeros (C.sc n) hf hg).homologyIso

section Projective

variable [Module.Projective R L]

/-- For a projective abelian Lie module with trivial coefficients, the
actual degree-`n` exterior Hom module computes linear enveloping Ext. -/
def abelianExteriorHomIsoExtOfProjective (n : ℕ) :
    ModuleCat.of R ((⋀[R]^n L) →ₗ[R] M) ≅ leftEnvelopingExt R L M n :=
  (leftCoefficientHomologyIsoHomOfAbelian R L M hAction n).symm ≪≫
    leftCoefficientHomologyIsoExtOfProjective R L M n

/-- The corresponding all-degree derived-category Ext comparison. -/
def abelianExteriorHomIsoDerivedExtOfProjective (n : ℕ) :
    ModuleCat.of R ((⋀[R]^n L) →ₗ[R] M) ≅
      ModuleCat.of R (Abelian.Ext (liftedEnvelopingTrivial.{u, v, w} R L)
        (liftedLeftCoefficient R L M) n) :=
  (leftCoefficientHomologyIsoHomOfAbelian R L M hAction n).symm ≪≫
    leftCoefficientHomologyIsoDerivedExtOfProjective R L M n

/-- The corresponding all-degree right-derived linear Hom comparison. -/
def abelianExteriorHomIsoRightDerivedOfProjective (n : ℕ) :
    ModuleCat.of R ((⋀[R]^n L) →ₗ[R] M) ≅
      ((((linearCoyoneda R (ModuleCat.{max u v w}
        (UniversalEnvelopingAlgebra R L))).obj
        (op (liftedEnvelopingTrivial.{u, v, w} R L))).rightDerived n).obj
        (liftedLeftCoefficient R L M)) :=
  (leftCoefficientHomologyIsoHomOfAbelian R L M hAction n).symm ≪≫
    leftCoefficientHomologyIsoRightDerivedOfProjective R L M n

end Projective

end ChevalleyEilenberg
