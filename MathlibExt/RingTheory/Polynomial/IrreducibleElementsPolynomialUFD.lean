/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Irreducible elements of the polynomial ring over a unique factorization domain

An element of `A[X]`, for a unique factorization domain `A` with fraction field `F`, is irreducible
exactly when it is an irreducible constant, or a nonconstant primitive polynomial irreducible in
`F[X]`. A nonconstant irreducible polynomial is primitive (`Irreducible.isPrimitive`), and Gauss's
lemma (`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`) compares
irreducibility in `A[X]` and `F[X]` for primitive polynomials.

Source: J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, Corollary 4.8.
-/

namespace MetaMathlibExt

open Polynomial

/-- A constant polynomial over a domain is irreducible exactly when its value is. -/
private theorem irreducible_C_iff' {R : Type*} [CommRing R] [IsDomain R] (c : R) :
    Irreducible (C c) ↔ Irreducible c := by
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit (hu.map C), fun a b hab => ?_⟩
    have := h.isUnit_or_isUnit (show C c = C a * C b by rw [hab, C_mul])
    exact this.imp isUnit_C.mp isUnit_C.mp
  · intro h
    refine ⟨fun hu => h.not_isUnit (isUnit_C.mp hu), fun a b hab => ?_⟩
    have hc0 : C c ≠ 0 := C_ne_zero.mpr h.ne_zero
    have ha0 : a ≠ 0 := by rintro rfl; exact hc0 (by rw [hab, zero_mul])
    have hb0 : b ≠ 0 := by rintro rfl; exact hc0 (by rw [hab, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 0 := by
      rw [← natDegree_mul ha0 hb0, ← hab, natDegree_C]
    have ha : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hb : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hc : c = a.coeff 0 * b.coeff 0 := by
      apply C_injective
      rw [C_mul, ← ha, ← hb, hab]
    rcases h.isUnit_or_isUnit hc with hu | hu
    · left
      rw [ha]
      exact hu.map C
    · right
      rw [hb]
      exact hu.map C

@[expose] public section

/-- **Irreducible elements of the polynomial ring over a unique factorization domain.** Let $A$ be
a unique factorization domain with field of fractions $F$. An element of $A[X]$ is irreducible in
$A[X]$ if and only if it is one of the following:

1. a constant polynomial $c$, where $c$ is an irreducible element of $A$;
2. a nonconstant primitive polynomial $f \in A[X]$ that is irreducible in $F[X]$.

Here an element of an integral domain is irreducible if it is neither zero nor a unit and in every
factorization of it as a product of two elements one of the factors is a unit.

Source: J. S. Milne, *A Primer of Commutative Algebra*, version 4.03 (23 March 2020),
<https://www.jmilne.org/math/xnotes/CA.pdf>, Section 4, Corollary 4.8, p. 17. -/
public theorem irreducible_iff_C_or_isPrimitive_irreducible_map {A : Type*} [CommRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] (F : Type*) [Field F] [Algebra A F]
    [IsFractionRing A F] (g : A[X]) :
    Irreducible g ↔ (∃ c : A, g = C c ∧ Irreducible c) ∨
      (0 < g.natDegree ∧ g.IsPrimitive ∧ Irreducible (g.map (algebraMap A F))) := by
  classical
  let _ : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid A := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  constructor
  · intro hg
    rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
    · left
      refine ⟨g.coeff 0, eq_C_of_natDegree_eq_zero h0, ?_⟩
      rw [← irreducible_C_iff', ← eq_C_of_natDegree_eq_zero h0]
      exact hg
    · right
      have hprim := hg.isPrimitive hpos.ne'
      exact ⟨hpos, hprim, (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hg⟩
  · rintro (⟨c, rfl, hc⟩ | ⟨-, hprim, hmap⟩)
    · exact (irreducible_C_iff' c).mpr hc
    · exact (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mpr hmap

end

end MetaMathlibExt
