/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordExactScalarRestriction
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordCofinalFunctorModels
public import MathlibExtTest.CategoryTheory.Limits.Shapes.FiniteWordSixCoefficientObstructions
public import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Integral coefficient primitives and a genuinely nonflat tensor functor

The original integer polynomial scalar-one boundary and the scalar-two/three
boundaries over \((\mathbb Z/6)[X]\) remain nonzero after native scalar
restriction to integral modules. The actual restricted residue values are
\(-1,-2,-3\), using the same original primitive maps.

Separately, tensoring integral modules on the left by \(\mathbb Z/6\) does not
preserve finite limits or all exact short complexes. This follows from the
native flatness criteria and the already proved integral nonflatness. An
explicit nonzero tensor-unit element is annihilated by six. These controls do
not assume the selected preservation data for the nonflat tensor functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact.PolynomialCoefficient
open MathlibExtTest.FiniteWordSixCoefficientObstructions

namespace MathlibExtTest.FiniteWordIntegralFunctorPrimitives

/-- **The actual integer polynomial boundary survives scalar restriction.**
For \(A=\mathbb Z[X]\), the original period-one scalar-one coefficient data
and the native restriction functor \(A\)-modules to integral modules give
\[
\partial_{\mathbb Z}\ne0.
\]
The original primitive residue is \(-1\), and restriction is faithful.

Source: derived here. -/
theorem integer_restricted_boundary_ne_zero :
    (coefficients ℤ 1).restrictedCoefficientBoundary (by decide)
      (Int.castRingHom (Polynomial ℤ)) ≠ 0 :=
  (coefficients ℤ 1).restrictedCoefficientBoundary_ne_zero (by decide)
    (Int.castRingHom (Polynomial ℤ)) (boundary_ne_zero ℤ 1 (by decide))

/-- **Both actual six-element boundaries survive integral scalar restriction.**
For \(A=(\mathbb Z/6)[X]\), retain the two original scalar choices and the
native integral restriction functor. Then
\[
\partial_{\mathbb Z,2}\ne0,\qquad\partial_{\mathbb Z,3}\ne0.
\]
No flatness of \(A\) as an integral module is required for restriction.

Source: derived here. -/
theorem mod_six_restricted_boundaries_ne_zero :
    (coefficients (ZMod 6) 2).restrictedCoefficientBoundary (by decide)
        (Int.castRingHom (Polynomial (ZMod 6))) ≠ 0 ∧
    (coefficients (ZMod 6) 3).restrictedCoefficientBoundary (by decide)
        (Int.castRingHom (Polynomial (ZMod 6))) ≠ 0 := by
  exact ⟨(coefficients (ZMod 6) 2).restrictedCoefficientBoundary_ne_zero (by decide)
      (Int.castRingHom (Polynomial (ZMod 6))) both_boundaries_ne_zero.1,
    (coefficients (ZMod 6) 3).restrictedCoefficientBoundary_ne_zero (by decide)
      (Int.castRingHom (Polynomial (ZMod 6))) both_boundaries_ne_zero.2⟩

/-- **The scalar-two original primitive retains its actual integral residue.**
Let \(U\) restrict \((\mathbb Z/6)[X]\)-modules to integral modules. For the
original native point \(x\), positive boundary \(\partial\), and residue map
\(\bar e\),
\[
U(x\partial\bar e)(1)=-2\in\mathbb Z/6.
\]
This uses the literal underlying map of the original native primitive.

Source: derived here. -/
theorem mod_six_integral_residue_two :
    ((ModuleCat.restrictScalars (Int.castRingHom (Polynomial (ZMod 6)))).map
      ((lastKernelPoint (ZMod 6) 2 ≫ (coefficients (ZMod 6) 2).boundary (by decide)) ≫
        residue (ZMod 6) 2)).hom (1 : Polynomial (ZMod 6)) = -(2 : ZMod 6) := by
  change ((lastKernelPoint (ZMod 6) 2 ≫
    (coefficients (ZMod 6) 2).boundary (by decide)) ≫ residue (ZMod 6) 2).hom 1 = -2
  exact boundary_residue_one (ZMod 6) 2

/-- **The scalar-three original primitive retains the complementary residue.**
For the same native integral restriction functor and original scalar-three
coefficient family,
\[
U(x\partial\bar e)(1)=-3\in\mathbb Z/6.
\]

Source: derived here. -/
theorem mod_six_integral_residue_three :
    ((ModuleCat.restrictScalars (Int.castRingHom (Polynomial (ZMod 6)))).map
      ((lastKernelPoint (ZMod 6) 3 ≫ (coefficients (ZMod 6) 3).boundary (by decide)) ≫
        residue (ZMod 6) 3)).hom (1 : Polynomial (ZMod 6)) = -(3 : ZMod 6) := by
  change ((lastKernelPoint (ZMod 6) 3 ≫
    (coefficients (ZMod 6) 3).boundary (by decide)) ≫ residue (ZMod 6) 3).hom 1 = -3
  exact boundary_residue_one (ZMod 6) 3

/-- **The original integral tensor coefficient object.** Use the actual
integral module
\[
N=\operatorname{ModuleCat.of}_{\mathbb Z}(\mathbb Z/6).
\]
The coefficient ring of the tensor functor is \(\mathbb Z\).

Source: derived here. -/
abbrev sixIntegral : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)

/-- **The actual nonflat integral tensor functor fails finite-limit preservation.**
For \(N=\mathbb Z/6\) as an integral module,
\[
\neg\operatorname{PreservesFiniteLimits}(N\otimes_{\mathbb Z}-).
\]
This is the native categorical flatness criterion applied to the already
proved integral nonflatness, not an assumed failure of a comparison map.

Source: derived here. -/
theorem tensor_six_not_preservesFiniteLimits :
    ¬ PreservesFiniteLimits (tensorLeft sixIntegral) := by
  intro h
  exact integral_mod_six_not_flat
    ((Module.Flat.iff_preservesFiniteLimits_tensorLeft sixIntegral).2 h)

/-- **Some actual integral exact short complex loses exactness under tensor six.**
For the original native integral tensor functor,
\[
\exists S\text{ exact},\quad (N\otimes_{\mathbb Z}S)\text{ is not exact}.
\]
The native flatness criterion proves existence of a genuine input short complex;
no output exactness or connecting-square hypothesis is introduced.

Source: derived here. -/
theorem tensor_six_exists_nonexact_shortComplex :
    ∃ S : ShortComplex (ModuleCat.{0} ℤ), S.Exact ∧ ¬ (S.map (tensorLeft sixIntegral)).Exact := by
  classical
  by_contra h
  apply integral_mod_six_not_flat
  apply (Module.Flat.iff_lTensor_preserves_shortComplex_exact sixIntegral).2
  intro S hS
  by_contra hbad
  exact h ⟨S, hS, hbad⟩

/-- **The actual integral tensor unit is nonzero.** In the native tensor
module \((\mathbb Z/6)\otimes_{\mathbb Z}\mathbb Z\),
\[
1\otimes1\ne0.
\]
The native right-unit linear equivalence sends this element to the nonzero
coefficient one in \(\mathbb Z/6\).

Source: derived here. -/
theorem tensor_unit_ne_zero :
    TensorProduct.tmul ℤ (1 : ZMod 6) (1 : ℤ) ≠ 0 := by
  intro h
  have he := congrArg (TensorProduct.rid ℤ (ZMod 6)) h
  exact (by decide : (1 : ZMod 6) ≠ 0) (by simpa using he)

/-- **Six annihilates the actual nonzero integral tensor unit.**
For the same native tensor module,
\[
6\,(1\otimes1)=0.
\]
This is the actual coefficient torsion relation, retained independently of any
selected exact-functor hypothesis.

Source: derived here. -/
theorem six_smul_tensor_unit_zero :
    (6 : ℤ) • TensorProduct.tmul ℤ (1 : ZMod 6) (1 : ℤ) = 0 := by
  let L : ZMod 6 →ₗ[ℤ] TensorProduct ℤ (ZMod 6) ℤ :=
    (TensorProduct.mk ℤ (ZMod 6) ℤ).flip (1 : ℤ)
  change (6 : ℤ) • L (1 : ZMod 6) = 0
  rw [← L.map_smul, show (6 : ℤ) • (1 : ZMod 6) = 0 by decide, L.map_zero]

end MathlibExtTest.FiniteWordIntegralFunctorPrimitives
