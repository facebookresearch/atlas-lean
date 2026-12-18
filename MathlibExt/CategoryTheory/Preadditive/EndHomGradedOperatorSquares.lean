/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomOperatorPowerSquares
public import MathlibExt.CategoryTheory.Preadditive.EndHomRangePowerLayers

/-!
# Actual operator squares induce graded kernel and range layer maps

An actual original commuting End-Hom square sends every actual power kernel
and range to its target counterpart. The previous-kernel and next-range
denominators are preserved, so native quotient maps induce the two actual
graded layer transports. These give genuine morphisms of the two original
graded short exact sequences.

No injectivity, splitting or expected layer isomorphism is assumed. The
original End powers, Hom witnesses and quotient denominators are retained.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X X' Y Y' : E}

/-- **An actual operator square induces the original graded kernel quotient map.**
The native map sends \([f]\in K_{n+1}/K_n\) to \([L(f)]\in K'_{n+1}/K'_n\).

**Context.** The proved power square preserves both actual kernel
submodules; no expected quotient comparison is an input.

Source: derived here. -/
def gradedKernelSquareMap (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ) :
    ((postOperator X (e ^ (n + 1))).ker ⧸ kernelLayerSubmodule X e n) →ₗ[ℤ]
      ((postOperator X' (e' ^ (n + 1))).ker ⧸ kernelLayerSubmodule X' e' n) :=
  (kernelLayerSubmodule X e n).mapQ (kernelLayerSubmodule X' e' n)
    (squareKernelMap (e ^ (n + 1)) (e' ^ (n + 1)) L
      (operatorSquare_powers e e' L hL (n + 1))) (by
        intro f hf
        change postOperator X (e ^ n) f = 0 at hf
        change postOperator X' (e' ^ n) (L f) = 0
        have hp := LinearMap.congr_fun (operatorSquare_powers e e' L hL n) (f : X ⟶ Y)
        change L (postOperator X (e ^ n) f) = postOperator X' (e' ^ n) (L f) at hp
        rw [← hp, hf, L.map_zero])

/-- **The graded kernel map retains its original quotient representative.**
The value of the native class of \(f\) is the class of the actual
next-kernel restriction of \(L(f)\).

Source: derived here. -/
@[simp] theorem gradedKernelSquareMap_mk (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ)
    (f : (postOperator X (e ^ (n + 1))).ker) :
    gradedKernelSquareMap e e' L hL n (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (squareKernelMap (e ^ (n + 1)) (e' ^ (n + 1)) L
        (operatorSquare_powers e e' L hL (n + 1)) f) := rfl

/-- **An actual operator square gives the original kernel-layer range sequence morphism.**
The three maps are the actual kernel quotient map and the native
range restrictions in powers \(n\) and \(n+1\).

**Context.** Both graded short exact sequences retain their original
operators, ranges and quotient denominators; the power-square equations prove both squares.

Source: derived here. -/
def kernelLayerRangeSquare (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ) :
    kernelLayerRangeSequence X e n ⟶ kernelLayerRangeSequence X' e' n where
  τ₁ := ModuleCat.ofHom (gradedKernelSquareMap e e' L hL n)
  τ₂ := ModuleCat.ofHom (squareRangeMap (e ^ n) (e' ^ n) L
    (operatorSquare_powers e e' L hL n))
  τ₃ := ModuleCat.ofHom (squareRangeMap (e ^ (n + 1)) (e' ^ (n + 1)) L
    (operatorSquare_powers e e' L hL (n + 1)))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := (kernelLayerSubmodule X e n).mkQ_surjective q
    apply Subtype.ext
    exact (LinearMap.congr_fun (operatorSquare_powers e e' L hL n) (f : X ⟶ Y)).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact (LinearMap.congr_fun hL (y : X ⟶ Y)).symm

/-- **The actual operator square induces the original graded range quotient map.**
The native map sends \([f]\in I_n/I_{n+1}\) to \([L(f)]\in I'_n/I'_{n+1}\).

**Context.** The next-power range restriction preserves the actual
denominator; the same original Hom values remain in both quotients.

Source: derived here. -/
def gradedRangeSquareMap (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ) :
    ((postOperator X (e ^ n)).range ⧸ rangeLayerSubmodule X e n) →ₗ[ℤ]
      ((postOperator X' (e' ^ n)).range ⧸ rangeLayerSubmodule X' e' n) :=
  (rangeLayerSubmodule X e n).mapQ (rangeLayerSubmodule X' e' n)
    (squareRangeMap (e ^ n) (e' ^ n) L (operatorSquare_powers e e' L hL n)) (by
      intro y hy
      change (y : X ⟶ Y) ∈ (postOperator X (e ^ (n + 1))).range at hy
      exact (squareRangeMap (e ^ (n + 1)) (e' ^ (n + 1)) L
        (operatorSquare_powers e e' L hL (n + 1)) ⟨(y : X ⟶ Y), hy⟩).property)

/-- **The original graded range-cokernel sequences retain the actual square.**
The maps are the actual range quotient map and native cokernel
restrictions in powers \(n+1\) and \(n\).

**Context.** Each quotient map retains the original Hom representative;
no expected range comparison or coefficient-functor exactness is assumed.

Source: derived here. -/
def rangeLayerCokernelSquare (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ) :
    rangeLayerCokernelSequence X e n ⟶ rangeLayerCokernelSequence X' e' n where
  τ₁ := ModuleCat.ofHom (gradedRangeSquareMap e e' L hL n)
  τ₂ := ModuleCat.ofHom (squareCokernelMap (e ^ (n + 1)) (e' ^ (n + 1)) L
    (operatorSquare_powers e e' L hL (n + 1)))
  τ₃ := ModuleCat.ofHom (squareCokernelMap (e ^ n) (e' ^ n) L
    (operatorSquare_powers e e' L hL n))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨y, rfl⟩ := (rangeLayerSubmodule X e n).mkQ_surjective q
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨y, rfl⟩ := (postOperator X (e ^ (n + 1))).range.mkQ_surjective q
    rfl

end MathlibExt.EndHom
