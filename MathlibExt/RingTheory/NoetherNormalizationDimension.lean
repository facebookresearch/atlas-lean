/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.IntegralKrullDim
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# The number of variables of a Noether normalization is the dimension

If an injective `K`-algebra map from `K[z₁, …, zₙ]` makes `R` a finite module, then `R` is integral
over the polynomial ring, so they have the same Krull dimension
(`ringKrullDim_eq_of_integral_of_injective`), which is `n`
(`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`). By Noether normalization
(`exists_finite_inj_algHom_of_fg`), every nonzero finitely generated `K`-algebra has such a map, so
its dimension is a natural number.

Source: Andreas Gathmann, *Commutative Algebra*, class notes, 2013/14, Remark 11.10.
-/

namespace MetaMathlibExt

/-- The polynomial ring in `n` variables over a field has Krull dimension `n`. -/
private theorem ringKrullDim_mvPolynomial_fin (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) K) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]

/-- A finite injective map from a polynomial ring preserves the Krull dimension. -/
private theorem ringKrullDim_eq_of_finite_injective {K R : Type*} [Field K] [CommRing R]
    [Algebra K R] {n : ℕ} (f : MvPolynomial (Fin n) K →ₐ[K] R) (hinj : Function.Injective f)
    (hfin : f.Finite) : ringKrullDim R = ringKrullDim (MvPolynomial (Fin n) K) := by
  let _ : Algebra (MvPolynomial (Fin n) K) R := f.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) K) R := hfin
  have : Algebra.IsIntegral (MvPolynomial (Fin n) K) R := Algebra.IsIntegral.of_finite _ _
  exact ringKrullDim_eq_of_integral_of_injective hinj

@[expose] public section

/-- **The number of variables of a Noether normalization is the dimension.** Let $K$ be a field
and $R$ a nonzero finitely generated commutative $K$-algebra. Suppose that a $K$-algebra embedding
$P = K[z_1, \ldots, z_n] \hookrightarrow R$ makes $R$ a finitely generated $P$-module. Then
$\dim R = \dim P = n$. In particular, the Krull dimension of every nonzero finitely generated
commutative $K$-algebra is a nonnegative integer.

Source: Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14,
Chapter 11, Remark 11.10; Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*,
Theorem (15.13), p. 92. -/
public theorem ringKrullDim_eq_of_noetherNormalization {K R : Type*} [Field K] [CommRing R]
    [Nontrivial R] [Algebra K R] [Algebra.FiniteType K R] {n : ℕ}
    (f : MvPolynomial (Fin n) K →ₐ[K] R) (hinj : Function.Injective f) (hfin : f.Finite) :
    ringKrullDim R = ringKrullDim (MvPolynomial (Fin n) K) ∧
      ringKrullDim (MvPolynomial (Fin n) K) = n ∧ ∃ m : ℕ, ringKrullDim R = m := by
  refine ⟨ringKrullDim_eq_of_finite_injective f hinj hfin, ringKrullDim_mvPolynomial_fin K n, ?_⟩
  obtain ⟨s, g, hg, hgf⟩ := exists_finite_inj_algHom_of_fg K R
  exact ⟨s, (ringKrullDim_eq_of_finite_injective g hg hgf).trans
    (ringKrullDim_mvPolynomial_fin K s)⟩

end

end MetaMathlibExt
