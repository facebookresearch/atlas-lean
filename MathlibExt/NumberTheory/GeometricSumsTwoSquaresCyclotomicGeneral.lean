/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Every cyclotomic polynomial with index divisible by four is a sum of two squares

For an odd index, polynomial negation identifies the doubled cyclotomic index.
Separating even and odd powers gives two integer-polynomial squares after a
substitution by `-X ^ 2`. Expansion at two then handles arbitrary positive indices.

Source: Halbeisen, Hungerbühler and Lemmermeyer,
*Geometric Sums as Sums of Two Squares*, INTEGERS 26 (2026), A30, Proposition 4.
<https://math.colgate.edu/~integers/aa30/aa30.pdf>
-/

set_option autoImplicit false

open Polynomial

namespace MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

private theorem cyclotomic_two_mul_odd (n : ℕ) (hn : Odd n) (h3 : 2 < n) :
    cyclotomic (2 * n) ℤ = (cyclotomic n ℤ).comp (-X) := by
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (n : ℂ))
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have hneg : IsPrimitiveRoot (-ζ) (2 * n) := by
    convert IsPrimitiveRoot.orderOf (-ζ)
    rw [neg_eq_neg_one_mul, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
    · simp [hz.eq_orderOf]
    · simp [← hz.eq_orderOf, hn]
  have hroot : aeval (-ζ) ((cyclotomic n ℤ).comp (-X)) = 0 := by
    rw [aeval_comp]
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hz.isRoot_cyclotomic (by omega : 0 < n)
  have hdiv : cyclotomic (2 * n) ℤ ∣ (cyclotomic n ℤ).comp (-X) := by
    rw [cyclotomic_eq_minpoly hneg (by omega)]
    exact minpoly.isIntegrallyClosed_dvd (hneg.isIntegral (by omega)) hroot
  have hmon : ((cyclotomic n ℤ).comp (-X)).Monic := by
    have hlc : (cyclotomic n ℤ).leadingCoeff = 1 := cyclotomic.monic n ℤ
    simp only [Monic, comp_neg_X_leadingCoeff_eq, hlc, mul_one,
      natDegree_cyclotomic, (Nat.totient_even h3).neg_one_pow]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic (2 * n) ℤ) hmon hdiv
  have hdeg : ((cyclotomic n ℤ).comp (-X)).natDegree = n.totient := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_cyclotomic]
  rw [hdeg, natDegree_cyclotomic, Nat.totient_mul hn.coprime_two_left]
  simp

private theorem polynomial_even_odd (f : ℤ[X]) :
    ∃ E O : ℤ[X], f = E.comp (X ^ 2) + X * O.comp (X ^ 2) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨E, O, h⟩ := hf
    obtain ⟨E', O', h'⟩ := hg
    refine ⟨E + E', O + O', ?_⟩
    simp only [add_comp]
    rw [h, h']
    ring
  | monomial n c =>
    have he : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    rcases he with he | he
    · refine ⟨monomial (n / 2) c, 0, ?_⟩
      simp only [zero_comp, mul_zero, add_zero, monomial_comp, ← pow_mul]
      rw [← C_mul_X_pow_eq_monomial, ← he]
    · refine ⟨0, monomial (n / 2) c, ?_⟩
      simp only [zero_comp, zero_add, monomial_comp, ← pow_mul]
      rw [← C_mul_X_pow_eq_monomial]
      nth_rw 1 [he]
      rw [pow_succ]
      ring

private theorem cyclotomic_four_odd_sq (n : ℕ) (hn : Odd n) (h3 : 2 < n) :
    ∃ A B : ℤ[X], cyclotomic (4 * n) ℤ = A ^ 2 + B ^ 2 := by
  let f : ℤ[X] := cyclotomic n ℤ
  have hnot : ¬2 ∣ n := (Nat.prime_two.coprime_iff_not_dvd).mp hn.coprime_two_left
  have hprod : f.comp (X ^ 2) = f * f.comp (-X) := by
    have h := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hnot ℤ
    rw [show n * 2 = 2 * n by omega, cyclotomic_two_mul_odd n hn h3] at h
    simpa [f, Polynomial.expand_eq_comp_X_pow, mul_comm] using h
  have hfour : cyclotomic (4 * n) ℤ = f.comp (-(X ^ 2)) := by
    have h := cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_mul_right 2 n) ℤ
    rw [cyclotomic_two_mul_odd n hn h3] at h
    simpa [f, Polynomial.expand_eq_comp_X_pow, comp_assoc, neg_comp,
      X_comp, show 2 * n * 2 = 4 * n by omega] using h.symm
  obtain ⟨E, O, hEO⟩ := polynomial_even_odd f
  have hneg : f.comp (-X) = E.comp (X ^ 2) - X * O.comp (X ^ 2) := by
    rw [hEO]
    simp only [add_comp, mul_comp, X_comp, comp_assoc, pow_comp]
    simp only [neg_sq]
    ring
  have hnorm : f = E ^ 2 - X * O ^ 2 := by
    apply Polynomial.expand_injective (R := ℤ) (n := 2) (by decide)
    simp only [Polynomial.expand_eq_comp_X_pow, sub_comp, pow_comp, mul_comp, X_comp]
    rw [hprod, hneg, hEO]
    ring
  refine ⟨E.comp (-(X ^ 2)), X * O.comp (-(X ^ 2)), ?_⟩
  rw [hfour, hnorm]
  simp only [sub_comp, pow_comp, mul_comp, X_comp]
  ring

/-- **Every cyclotomic polynomial $\Phi_{4q}$ is a sum of two squares.** For every integer
$q \ge 1$ there are polynomials $A, B \in \mathbb{Z}[x]$ such that the $4q$-th cyclotomic
polynomial $\Phi_{4q}$ over $\mathbb{Z}$ satisfies $\Phi_{4q} = A^2 + B^2$.

The paper gives the two squares explicitly, from a product over the primitive $4q$-th roots of
unity in the class $1 \pmod 4$; only their existence is stated here.

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", Proposition 4. -/
public theorem exists_sq_add_sq_eq_cyclotomic (q : ℕ) (hq : 1 ≤ q) :
    ∃ A B : ℤ[X], cyclotomic (4 * q) ℤ = A ^ 2 + B ^ 2 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases Nat.even_or_odd q with he | ho
    · obtain ⟨k, hk⟩ := he
      have hkpos : 1 ≤ k := by omega
      have hklt : k < q := by omega
      obtain ⟨A, B, hAB⟩ := ih k hklt hkpos
      have hexpand : expand ℤ 2 (cyclotomic (4 * k) ℤ) = cyclotomic (4 * q) ℤ := by
        rw [cyclotomic_expand_eq_cyclotomic Nat.prime_two
          (show 2 ∣ 4 * k from ⟨2 * k, by omega⟩)]
        congr 1
        omega
      refine ⟨A.comp (X ^ 2), B.comp (X ^ 2), ?_⟩
      rw [← hexpand, hAB, map_add, map_pow, map_pow]
      rfl
    · by_cases hq1 : q = 1
      · subst q
        refine ⟨X, 1, ?_⟩
        simpa using (Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two)
      · exact cyclotomic_four_odd_sq q ho (by
          obtain ⟨k, hk⟩ := ho
          omega)


end MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted
