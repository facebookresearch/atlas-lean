/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.Linarith

/-!
# The coefficient blocks of a prime-power root relation

A polynomial of degree below the order of the root vanishes precisely when its short
coefficient blocks are all copies of the first. Indeed, a short multiple of the cyclotomic
polynomial is formed by repeating its quotient at equally spaced powers of the variable.

## References

* A. Granville and Z. Rudnick, *Torsion Points on Curves*, §3, proof of Proposition 3.2,
  pp. 5–6, <https://dms.umontreal.ca/~andrew/PDF/torsion.pdf>.
-/

namespace Polynomial

open Finset

private lemma block_coeff (D p : ℕ) (Q : ℚ[X]) (hq : Q.natDegree < D)
    (r t : ℕ) (hr : r < D) (ht : t < p) :
    ((∑ i ∈ range p, (X : ℚ[X]) ^ (D*i)) * Q).coeff (r+D*t) = Q.coeff r := by
  rw [sum_mul,finsetSum_coeff,sum_eq_single t _ (by simp [ht]),coeff_X_pow_mul]
  intro j hj hjt; rw [coeff_X_pow_mul']; split_ifs with h
  · apply coeff_eq_zero_of_natDegree_lt
    rcases lt_or_gt_of_ne hjt with hlt | hgt
    · have hle := Nat.mul_le_mul_left D (show j+1 ≤ t by omega)
      rw [Nat.mul_add,Nat.mul_one] at hle; omega
    · have hle := Nat.mul_le_mul_left D (show t+1 ≤ j by omega)
      rw [Nat.mul_add,Nat.mul_one] at hle; omega
  · rfl

/-- **Rational coefficient relations at a primitive prime-power root.**
Let $p$ be prime, $k$ a nonnegative integer, $D=p^k$, and $\zeta$ a primitive root of unity
of order $pD$ in a field of characteristic zero. For a rational polynomial $f$ of degree
less than $pD$, $f(\zeta)=0$ if and only if each coefficient in a position $r+tD$ equals
the coefficient in position $r$, for $0\le r<D$ and $0\le t<p$.

Source: A. Granville and Z. Rudnick, *Torsion Points on Curves*, §3, proof of Proposition 3.2,
pp. 5–6, <https://dms.umontreal.ca/~andrew/PDF/torsion.pdf>. The prime-power coefficient
criterion is derived here. -/
public theorem prime_power_root_relation_iff {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) (k : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (f : ℚ[X]) (hf : f.natDegree < p ^ (k + 1)) :
    aeval ζ f = 0 ↔ ∀ r < p^k, ∀ t < p, f.coeff (r+p^k*t) = f.coeff r := by
  classical
  let D := p^k
  let Φ := cyclotomic (p ^ (k + 1)) ℚ
  have hD : 0 < D := pow_pos hp.pos _
  have hphi : Φ = ∑ i ∈ range p, (X : ℚ[X])^(D*i) := by
    simp only [Φ,cyclotomic_prime_pow_eq_geom_sum hp,pow_mul,D]
  have hdeg : Φ.natDegree = D*(p-1) := by
    rw [show Φ = _ from rfl,natDegree_cyclotomic,Nat.totient_prime_pow_succ hp]
  have hadd : D*(p-1)+D = p ^ (k + 1) := by
    rw [← Nat.mul_succ, show (p-1).succ = p by have := hp.pos; omega,pow_succ]
  rw [← minpoly.dvd_iff,← cyclotomic_eq_minpoly_rat hζ (pow_pos hp.pos _)]
  change Φ ∣ f ↔ _
  constructor
  · rintro ⟨Q,hQ⟩
    have hnz : Φ ≠ 0 := cyclotomic_ne_zero _ _
    have hsmall : Q.natDegree < D := by
      by_cases hz : Q = 0
      · simpa [hz] using hD
      · rw [hQ,natDegree_mul hnz hz,hdeg] at hf; omega
    have hc (r t) := block_coeff D p Q hsmall r t
    intro r hr t ht; rw [hQ,hphi,hc r t hr ht]
    simpa using (hc r 0 hr hp.pos).symm
  · intro H
    let Q := ofFn D fun i ↦ f.coeff i.val
    have hsmall : Q.natDegree < D := ofFn_natDegree_lt hD _
    refine ⟨Q,?_⟩; ext i
    by_cases hi : i < p ^ (k + 1)
    · let r := i % D; let t := i / D
      have hr : r < D := Nat.mod_lt i hD
      have ht : t < p := (Nat.div_lt_iff_lt_mul hD).mpr (by simpa [D,pow_succ,mul_comm] using hi)
      have hrt : r+D*t = i := Nat.mod_add_div i D
      rw [hphi,← hrt, block_coeff D p Q hsmall r t hr ht,H r hr t ht]
      simp [Q,hr]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]
      symm; apply coeff_eq_zero_of_natDegree_lt
      have hle := natDegree_mul_le (p := Φ) (q := Q); omega

end Polynomial
