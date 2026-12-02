/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Irreducibility from a primitive-root prime divisor

For coprime positive integers `a` and `d` and `m ≥ 2` with `m + 1` prime, the
arithmetic-progression polynomial of degree `m` is irreducible if `d` has a prime
factor `p` that is nonzero modulo `m + 1` and has multiplicative order `m` there.
Reduction modulo `p` gives a nonzero scalar multiple of a cyclotomic polynomial.
The first two coefficients give primitivity, and the leading coefficient survives reduction.

## References

* Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
  Arithmetic Progression*, INTEGERS 26 (2026), Article A92, pp. 1–17,
  Proposition 6, p. 11. https://math.colgate.edu/~integers/aa92/aa92.pdf
-/

open Polynomial

namespace MetaMathlibExt

/-- **Irreducibility when $d$ has a primitive-root prime factor.** Let $m \ge 2$ with $m + 1$
prime, and let $a$, $d$ be coprime positive integers. Suppose $d$ has a prime divisor $p$ that is
not divisible by $m + 1$ and whose residue modulo $m + 1$ has multiplicative order $m$ (that is,
$p$ is a primitive root modulo $m + 1$). Then the polynomial
$a x^m + (a + d) x^{m-1} + \cdots + (a + (m - 1)d) x + (a + md)$ is irreducible in
$\mathbb{Z}[x]$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 6
(`integers-2026-A92-prop-6`). -/
public theorem arithProgPoly_irreducible_of_primitiveRoot {m a d p : ℕ} (hm : 2 ≤ m)
    (hprime : (m + 1).Prime) (ha : 0 < a) (hd : 0 < d) (hcop : Nat.Coprime a d)
    (hp : p.Prime) (hpd : p ∣ d) (hpm : ¬ (m + 1) ∣ p)
    (hroot : orderOf (p : ZMod (m + 1)) = m) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (m + 1).Prime := ⟨hprime⟩
  let f : ℤ[X] := ∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)
  change Irreducible f
  let ρ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have ha₀ : (a : ZMod p) ≠ 0 := fun haz ↦
    (hp.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left hpd))
      ((ZMod.natCast_eq_zero_iff a p).mp haz)
  have hd₀ : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
  have hpq : ¬ p ∣ m + 1 := fun h ↦
    hpm ((Nat.prime_dvd_prime_iff_eq hp hprime).mp h ▸ dvd_rfl)
  have hcycl : Irreducible (cyclotomic (m + 1) (ZMod p)) := by
    apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hpq dvd_rfl
    rw [natDegree_cyclotomic, Nat.totient_prime hprime, Nat.add_sub_cancel,
      ← orderOf_units, ZMod.coe_unitOfCoprime, hroot]
  have hmap : f.map ρ = C (a : ZMod p) * cyclotomic (m + 1) (ZMod p) := by
    dsimp only [f]
    rw [Polynomial.map_sum, cyclotomic_prime, Finset.mul_sum, ← Finset.sum_range_reflect
      (fun i ↦ C (a : ZMod p) * X ^ i) (m + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    simp only [_root_.map_add, _root_.map_mul, _root_.map_natCast, hd₀, mul_zero, add_zero,
      Nat.add_sub_cancel]
  have hirr : Irreducible (f.map ρ) := by
    rw [hmap, irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha₀))]
    exact hcycl
  have hcoeff (k : ℕ) (hk : k ≤ m) : f.coeff k = (a : ℤ) + (m - k : ℕ) * (d : ℤ) := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m - k)]
    · rw [ite_eq_left (by omega : k = m - (m - k))]
    · intro i hi hne
      have hi' : i ≤ m := Finset.mem_range_succ_iff.mp hi
      exact ite_eq_right (by omega)
    · intro hnot
      exact (hnot (Finset.mem_range_succ_iff.mpr (Nat.sub_le ..))).elim
  have hlead : ρ f.leadingCoeff ≠ 0 := by
    have hfdeg : f.natDegree = m := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m i)
      · rw [hcoeff m le_rfl]
        exact (add_pos_of_pos_of_nonneg (by exact_mod_cast ha)
          (mul_nonneg (Int.natCast_nonneg _) (by exact_mod_cast hd.le))).ne'
    simpa [ρ, leadingCoeff, hfdeg, hcoeff m le_rfl] using ha₀
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    have hdiv := (C_dvd_iff_dvd_coeff c f).mp hc
    have hca : c ∣ (a : ℤ) := by simpa [hcoeff m le_rfl] using hdiv m
    have hcad : c ∣ (a : ℤ) + (d : ℤ) := by
      have hm₁ : m - (m - 1) = 1 := by omega
      simpa [hcoeff (m - 1) (Nat.sub_le ..), hm₁] using hdiv (m - 1)
    exact hcop.isCoprime.isUnit_of_dvd' hca (by simpa using dvd_sub hcad hca)
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom ρ), fun g h hgh ↦ ?_⟩
  have hnonzero : ρ g.leadingCoeff * ρ h.leadingCoeff ≠ 0 := by
    simpa only [hgh, leadingCoeff_mul, map_mul] using hlead
  have liftUnit (q : ℤ[X]) (hq : q ∣ f) (hql : ρ q.leadingCoeff ≠ 0)
      (hu : IsUnit (q.map ρ)) : IsUnit q := by
    have hdeg := (natDegree_map_eq_iff (f := ρ)).mpr (Or.inl hql)
    have hq₀ : q.natDegree = 0 := hdeg.symm.trans (natDegree_eq_zero_of_isUnit hu)
    rw [eq_C_of_natDegree_eq_zero hq₀] at hq ⊢
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ hq)
  have hfactor : f.map ρ = g.map ρ * h.map ρ := by rw [hgh, Polynomial.map_mul]
  exact (hirr.isUnit_or_isUnit hfactor).imp
    (liftUnit g (hgh ▸ dvd_mul_right _ _) (left_ne_zero_of_mul hnonzero))
    (liftUnit h (hgh ▸ dvd_mul_left _ _) (right_ne_zero_of_mul hnonzero))

end MetaMathlibExt
