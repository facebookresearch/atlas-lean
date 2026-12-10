/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveTorLieNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveAbelianCoefficients
public import MathlibExt.Algebra.Homology.HomologicalComplex.ZeroDifferentialClassNaturality

/-!
# Exterior tensor and balanced Tor with trivial right coefficients

Let `L` be an abelian Lie algebra over a commutative ring `R` and let `N`
be an arbitrary right enveloping module on which Lie generators act as
zero. The original signed bracket-and-action boundary is zero, so the
native homology of the coefficient complex is its actual exterior tensor
term in every degree. These classes are natural under genuine Lie and
coefficient maps, through the original chain-map components.

When the underlying Lie module is projective, the actual enveloping CE
resolution identifies these exterior tensor terms with balanced Tor.
No exterior-rank argument, freeness of `L`, or coefficient flatness is
used. Both the general zero-differential maps and the balanced tensor
construction are the existing native APIs.
-/

@[expose] public section
noncomputable section

universe u v w

open CategoryTheory MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [IsLieAbelian L]
  (N : ModuleCat.{w} (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ)
  (hAction : ∀ (x : L) (m : N), op (UniversalEnvelopingAlgebra.ι R x) • m = 0)

local instance abelianRightCommonTensor_additive
    (Q : ModuleCat.{max u v w} (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ) :
    (ModuleCat.BalancedTensor.functor R (UniversalEnvelopingAlgebra R L) Q :
      ModuleCat.{max u v w} (UniversalEnvelopingAlgebra R L) ⥤
        ModuleCat.{max u v w} R).Additive := ModuleCat.BalancedTensor.additive R _ Q

/-- The original right-coefficient boundary is zero on an abelian Lie
algebra with zero right-generator action, for arbitrary coefficients. -/
theorem rightCoefficientDifferential_eq_zero_of_abelian (n : ℕ) :
    coefficientDifferential R L (rightCoefficients R L N) n = 0 := by
  apply TensorProduct.ext'
  intro x m
  have h : (coefficientDifferential R L (rightCoefficients R L N) n).comp
      ((TensorProduct.mk R (⋀[R]^(n + 1) L) (rightCoefficients R L N)).flip m) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change coefficientDifferential R L (rightCoefficients R L N) n
      (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] m) = 0
    rw [rightEnvelopingCoefficientDifferential_apply_ιMulti_tmul,
      differential_apply_ιMulti, bracketBoundary_eq_zero_of_abelian]
    simp only [TensorProduct.zero_tmul, hAction, TensorProduct.tmul_zero,
      smul_zero, Finset.sum_const_zero, zero_add]
  exact LinearMap.congr_fun h x

/-- Every actual differential, including every shape-zero component,
vanishes in the existing right-coefficient complex. -/
theorem rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian (i j : ℕ) :
    (rightEnvelopingCoefficientComplex R L N).d i j = 0 := by
  by_cases hij : i = j + 1
  · subst i
    rw [coefficientComplex_d_succ,
      rightCoefficientDifferential_eq_zero_of_abelian R L N hAction,
      ModuleCat.ofHom_zero]
  · exact coefficientComplex_d_eq_zero R L (rightCoefficients R L N) i j hij

/-- The native zero-map homology data identify homology with the actual
exterior-first coefficient tensor in every degree. -/
def rightCoefficientHomologyIsoTensorOfAbelian (n : ℕ) :
    (rightEnvelopingCoefficientComplex R L N).homology n ≅
      ModuleCat.of R ((⋀[R]^n L) ⊗[R] rightCoefficients R L N) :=
  HomologicalComplex.zeroDifferentialHomologyIso
    (rightEnvelopingCoefficientComplex R L N) n
    (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R L N hAction)

/-- The actual class map of a coefficient tensor is the inverse of the
native homology-to-tensor coordinates. -/
theorem rightCoefficientClassMap_eq_inv_of_abelian (n : ℕ) :
    HomologicalComplex.zeroDifferentialClassMap
        (rightEnvelopingCoefficientComplex R L N) n
        (rightEnvelopingCoefficientComplex_d_eq_zero_of_abelian R L N hAction) =
      (rightCoefficientHomologyIsoTensorOfAbelian R L N hAction n).inv :=
  HomologicalComplex.zeroDifferentialClassMap_eq_inv _ n _

/-- A projective abelian Lie module with zero right-generator action has
balanced Tor computed by its actual exterior coefficient tensor. -/
def abelianExteriorTensorIsoTorOfProjective [Module.Projective R L] (n : ℕ) :
    ModuleCat.of R ((⋀[R]^n L) ⊗[R] rightCoefficients R L N) ≅
      rightEnvelopingTor R L N n :=
  (rightCoefficientHomologyIsoTensorOfAbelian R L N hAction n).symm ≪≫
    rightCoefficientHomologyIsoTorOfProjective R L N n

/-- The same computation in the common module-category universe used
for algebra-changing derived squares. -/
def abelianExteriorTensorIsoTorAtOfProjective [Module.Projective R L]
    (Q : ModuleCat.{max u v w} (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ)
    (hQ : ∀ (x : L) (m : Q), op (UniversalEnvelopingAlgebra.ι R x) • m = 0)
    (n : ℕ) :
    ModuleCat.of R ((⋀[R]^n L) ⊗[R] rightCoefficients R L Q) ≅
      ((ModuleCat.BalancedTensor.functor R (UniversalEnvelopingAlgebra R L) Q :
        ModuleCat.{max u v w} (UniversalEnvelopingAlgebra R L) ⥤
          ModuleCat.{max u v w} R).leftDerived n).obj
            (liftedEnvelopingTrivial.{u, v, max u v w} R L) :=
  (rightCoefficientHomologyIsoTensorOfAbelian R L Q hQ n).symm ≪≫
    projectiveRightCoefficientHomologyIsoTorAt.{u, v, 0, w} R L Q n

end ChevalleyEilenberg
