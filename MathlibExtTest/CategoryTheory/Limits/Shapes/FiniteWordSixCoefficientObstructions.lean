/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialCoefficientBoundary
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Actual scalar-two and scalar-three coefficient obstructions over six

Over \(R=\mathbb Z/6\), the period-one polynomial coefficient words with
scalars two and three give two actual nonzero positive boundaries. The original
last chosen-limit maps are not epic even though all homogeneous left limits
are proved zero and both coefficient module rows split.

The scalar words themselves are non-monic, witnessed by the complementary
nonzero constants three and two. Separately, the integral coefficient module
\(\mathbb Z/6\) is not flat over \(\mathbb Z\), as its nonzero element one is
annihilated by six. This does not assert nonflatness of its regular module over
its own coefficient ring.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact.PolynomialCoefficient

namespace MathlibExtTest.FiniteWordSixCoefficientObstructions

/-- **Both zero-divisor scalar words have nonzero actual boundaries.**
For \(R=\mathbb Z/6\), \(A=R[X]\), and the original split coefficient data,
\[
\partial_2\ne0,\qquad\partial_3\ne0.
\]
The actual residue values at the native last-kernel point are \(-2\) and \(-3\).

Source: derived here. -/
theorem both_boundaries_ne_zero :
    (coefficients (ZMod 6) 2).boundary (by decide) ≠ 0 ∧
      (coefficients (ZMod 6) 3).boundary (by decide) ≠ 0 := by
  exact ⟨boundary_ne_zero (ZMod 6) 2 (by decide),
    boundary_ne_zero (ZMod 6) 3 (by decide)⟩

/-- **Both original last-limit coefficient maps fail surjectivity.**
For the two scalar choices over \(R=\mathbb Z/6\),
\[
\neg\operatorname{Epi}(\ell_{23,2}),\qquad
\neg\operatorname{Epi}(\ell_{23,3}).
\]
These are the actual chosen-limit maps of the original triangular towers.

Source: derived here. -/
theorem both_last_limit_maps_not_epi :
    ¬ Epi ((coefficients (ZMod 6) 2).limitMap₂₃ (by decide)) ∧
      ¬ Epi ((coefficients (ZMod 6) 3).limitMap₂₃ (by decide)) := by
  exact ⟨lastLimitMap_not_epi (ZMod 6) 2 (by decide),
    lastLimitMap_not_epi (ZMod 6) 3 (by decide)⟩

/-- **Multiplication by two is a genuinely non-monic polynomial scalar.**
For \(A=(\mathbb Z/6)[X]\),
\[
2\,C(3)=0=2\,0,\qquad C(3)\ne0,
\]
so the original scalar-two endomorphism of \(A\) is not monic.

Source: derived here. -/
theorem scalar_two_not_mono :
    ¬ Mono (SequentialPolynomial.scalar (ZMod 6) (Polynomial.C 2)) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective _).1 h
  have he : (SequentialPolynomial.scalar (ZMod 6) (Polynomial.C 2)).hom
      (Polynomial.C (3 : ZMod 6)) =
        (SequentialPolynomial.scalar (ZMod 6) (Polynomial.C 2)).hom 0 := by
    rw [SequentialPolynomial.scalar_apply, SequentialPolynomial.scalar_apply,
      mul_zero, ← Polynomial.C_mul, show (2 : ZMod 6) * 3 = 0 by decide,
      Polynomial.C_0]
  have hc : (3 : ZMod 6) = 0 := Polynomial.C_injective (by simpa using hinj he)
  exact (by decide : (3 : ZMod 6) ≠ 0) hc

/-- **Multiplication by three has the complementary nonzero kernel element.**
For \(A=(\mathbb Z/6)[X]\),
\[
3\,C(2)=0=3\,0,\qquad C(2)\ne0,
\]
so the original scalar-three endomorphism is not monic.

Source: derived here. -/
theorem scalar_three_not_mono :
    ¬ Mono (SequentialPolynomial.scalar (ZMod 6) (Polynomial.C 3)) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective _).1 h
  have he : (SequentialPolynomial.scalar (ZMod 6) (Polynomial.C 3)).hom
      (Polynomial.C (2 : ZMod 6)) =
        (SequentialPolynomial.scalar (ZMod 6) (Polynomial.C 3)).hom 0 := by
    rw [SequentialPolynomial.scalar_apply, SequentialPolynomial.scalar_apply,
      mul_zero, ← Polynomial.C_mul, show (3 : ZMod 6) * 2 = 0 by decide,
      Polynomial.C_0]
  have hc : (2 : ZMod 6) = 0 := Polynomial.C_injective (by simpa using hinj he)
  exact (by decide : (2 : ZMod 6) ≠ 0) hc

/-- **The integral six-element coefficient module is not flat.**
For the original \(\mathbb Z\)-module \(\mathbb Z/6\),
\[
6\cdot1=0,\quad6\ne0,\quad1\ne0,
\qquad\neg\operatorname{Flat}_{\mathbb Z}(\mathbb Z/6).
\]
Native flatness over a domain would imply torsion freeness, contradicting these
actual integer and coefficient values.

Source: derived here. -/
theorem integral_mod_six_not_flat : ¬ Module.Flat ℤ (ZMod 6) := by
  intro h
  letI : Module.Flat ℤ (ZMod 6) := h
  have ht : Module.IsTorsionFree ℤ (ZMod 6) := inferInstance
  have hz := (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ) (M := ZMod 6)).1 ht
    (6 : ℤ) (1 : ZMod 6) (by decide)
  rcases hz with h6 | h1
  · exact (by decide : (6 : ℤ) ≠ 0) h6
  · exact (by decide : (1 : ZMod 6) ≠ 0) h1

end MathlibExtTest.FiniteWordSixCoefficientObstructions
