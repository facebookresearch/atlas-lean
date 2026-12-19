/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Eisenstein's criterion over a unique factorization domain

Over a unique factorization domain `R` with fraction field `F`, a polynomial satisfying
Eisenstein's conditions at an irreducible element `p` is irreducible in `F[X]`. The polynomial need
not be primitive: its primitive part satisfies the same conditions, since `p` does not divide the
content, so it is irreducible in `R[X]` (`Polynomial.irreducible_of_eisenstein_criterion`) and in
`F[X]` (`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`), and the content is
a unit of `F[X]`.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Proposition 1.16
and p. 13.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- **Eisenstein's criterion over a unique factorization domain.** Let $R$ be a unique
factorization domain with field of fractions $F$, let $m$ be a positive integer, and let
$f = a_m X^m + a_{m-1} X^{m-1} + \dots + a_0$ with $a_0, \dots, a_m \in R$. Suppose that there is
an irreducible element $p$ of $R$ such that $p$ does not divide $a_m$, $p$ divides each of
$a_{m-1}, \dots, a_0$, and $p^2$ does not divide $a_0$. Then $f$ is irreducible in $F[X]$: it is
nonconstant and is not a product of two polynomials of $F[X]$ of lower degree.

Here $m$ is the degree of $f$, since $a_m \ne 0$.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022),
<https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 1, Proposition 1.16, p. 12, and its
extension to unique factorization domains, p. 13. -/
public theorem irreducible_map_fraction_of_eisenstein {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (f : R[X]) (hdeg : 0 < f.natDegree) (p : R) (hp : Irreducible p)
    (hlead : ¬ p ∣ f.leadingCoeff) (hcoeff : ∀ i < f.natDegree, p ∣ f.coeff i)
    (hconst : ¬ p ^ 2 ∣ f.coeff 0) :
    Irreducible (f.map (algebraMap R F)) := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hfg : f = C f.content * f.primPart := f.eq_C_content_mul_primPart
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hc0 : f.content ≠ 0 := fun h => hf0 (content_eq_zero_iff.mp h)
  have hdegg : f.primPart.natDegree = f.natDegree := natDegree_primPart f
  have hcoeffg : ∀ i, f.coeff i = f.content * f.primPart.coeff i := by
    intro i
    conv_lhs => rw [hfg]
    exact coeff_C_mul _
  have hleadg : f.leadingCoeff = f.content * f.primPart.leadingCoeff := by
    rw [leadingCoeff, leadingCoeff, hdegg, hcoeffg]
  have hpc : ¬ p ∣ f.content := fun h => hlead (hleadg ▸ dvd_mul_of_dvd_left h _)
  have hg : Irreducible f.primPart := by
    refine irreducible_of_eisenstein_criterion (P := Ideal.span {p})
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hpp) ?_ ?_ ?_ ?_ f.isPrimitive_primPart
    · rw [Ideal.mem_span_singleton]
      exact fun h => hlead (hleadg ▸ dvd_mul_of_dvd_right h _)
    · intro n hn
      rw [Ideal.mem_span_singleton]
      have hn' : n < f.natDegree := hdegg ▸ coe_lt_degree.mp hn
      have h := hcoeff n hn'
      rw [hcoeffg] at h
      exact (hpp.dvd_or_dvd h).resolve_left hpc
    · exact natDegree_pos_iff_degree_pos.mp (hdegg ▸ hdeg)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact fun h => hconst (hcoeffg 0 ▸ dvd_mul_of_dvd_right h _)
  have hmap : Irreducible (f.primPart.map (algebraMap R F)) :=
    f.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map.mp hg
  have hunit : IsUnit (C (algebraMap R F f.content)) :=
    isUnit_C.mpr (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hc0))
  rw [hfg, Polynomial.map_mul, map_C]
  exact (irreducible_isUnit_mul hunit).mpr hmap

end

end MetaMathlibExt
