/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# A Legendre-symbol congruence for generalized central trinomial coefficients

The truncated sum is the middle coefficient of a power of a shifted quadratic, by the
geometric sum identity in characteristic `p`. Summing that polynomial over `ZMod p`
recovers the middle coefficient and counts the roots of the quadratic.
-/

namespace MathlibExt.NumberTheory.DelannoyTriangleWanted

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

-- Positive exponents between `p - 1` and `2 * (p - 1)` may be reduced by `p - 1`.
private lemma pow_sub_card_sub_one (x : ZMod p) {i : ℕ} (hi : p - 1 < i) :
    x ^ i = x ^ (i - (p - 1)) := by
  by_cases hx : x = 0
  · simp [hx, zero_pow (by omega : i ≠ 0), zero_pow (by omega : i - (p - 1) ≠ 0)]
  · conv_lhs => rw [← Nat.sub_add_cancel hi.le, pow_add, ZMod.pow_card_sub_one_eq_one hx, mul_one]

private lemma sum_pow_card_sub_one : (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  have h (x : ZMod p) : x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0 <;> simp [ZMod.pow_card_sub_one, hx]
  simp_rw [h]
  rw [sum_sub_distrib]
  simp [ZMod.card]

-- Only powers `p - 1` and `2 * (p - 1)` contribute to the sum of evaluations.
private lemma sum_eval_eq_neg_coeff_sub_one {f : (ZMod p)[X]}
    (hf : IsMonicOfDegree f (2 * (p - 1))) :
    (∑ x : ZMod p, f.eval x) = -f.coeff (p - 1) - 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hdegree : f.natDegree < 2 * (p - 1) + 1 := by rw [hf.natDegree_eq]; omega
  simp_rw [eval_eq_sum_range' hdegree]
  rw [sum_comm, sum_range_succ]
  simp_rw [← mul_sum]
  have htop : f.coeff (2 * (p - 1)) = 1 := (isMonicOfDegree_iff ..).mp hf |>.2
  rw [htop, one_mul]
  simp_rw [pow_sub_card_sub_one _ (by omega : p - 1 < 2 * (p - 1)),
    show 2 * (p - 1) - (p - 1) = p - 1 by omega, sum_pow_card_sub_one]
  rw [sub_eq_add_neg, sum_eq_single_of_mem (p - 1) (mem_range.mpr (by omega))]
  · rw [sum_pow_card_sub_one]
    ring
  · intro i hi hne
    have hil := mem_range.mp hi
    suffices (∑ x : ZMod p, x ^ i) = 0 by rw [this, mul_zero]
    by_cases hlt : i < p - 1
    · exact FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa only [ZMod.card] using hlt)
    · simp_rw [pow_sub_card_sub_one _ (by omega : p - 1 < i)]
      exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)

-- Completing the square gives the square-root count, including discriminant zero.
private lemma sum_quadratic_pow (d c : ZMod p) (hp2 : p ≠ 2) :
    (∑ x : ZMod p, (x ^ 2 + d * x + c) ^ (p - 1)) =
      -(quadraticChar (ZMod p) (d ^ 2 - 4 * c) : ZMod p) - 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let : NeZero (2 : ZMod p) := ⟨Ring.two_ne_zero hchar⟩
  let e : Equiv.Perm (ZMod p) := (Equiv.mulLeft₀ 2 (NeZero.ne _)).trans (Equiv.addRight d)
  have hzero (x : ZMod p) : x ^ 2 + d * x + c = 0 ↔ (e x) ^ 2 = d ^ 2 - 4 * c := by
    change _ ↔ (2 * x + d) ^ 2 = _
    simpa only [one_mul, ← pow_two, discrim, mul_one, eq_comm (a := (2 * x + d) ^ 2)] using
      (quadratic_eq_zero_iff_discrim_eq_sq (b := d) (c := c) one_ne_zero x)
  have hind (x : ZMod p) : (x ^ 2 + d * x + c) ^ (p - 1) =
      1 - (if (e x) ^ 2 = d ^ 2 - 4 * c then 1 else 0) := by
    by_cases hx : x ^ 2 + d * x + c = 0 <;> simp [ZMod.pow_card_sub_one, hx, ← hzero x]
  have hcount := congrArg (Int.castRingHom (ZMod p))
    (quadraticChar_card_sqrts hchar (d ^ 2 - 4 * c))
  simp only [map_natCast, map_add, map_one, Int.coe_castRingHom, Set.toFinset_ofPred] at hcount
  simp_rw [hind]
  rw [sum_sub_distrib, Equiv.sum_comp e (fun x ↦ if x ^ 2 = d ^ 2 - 4 * c then (1 : ZMod p) else 0),
    sum_boole, hcount]
  simp only [sum_const, nsmul_one, card_univ, ZMod.card, ZMod.natCast_self, zero_sub]
  ring

/-- **Lemma 12** (Sun, Theorem 1.2(i)): for an odd prime
`p`, `b, c ∈ ℤ` and `m ≢ 0 (mod p)`,
`∑_{k=0}^{p-1} T_k(b, c) / m^k ≡ (((m - b)² - 4c)/p) (mod p)`,
with `1/m^k` read as `(m⁻¹)^k` in `ZMod p`. When the discriminant is zero in `ZMod p`,
the Legendre symbol is zero, so the sum also vanishes.

Source: Chahinaze Djadi and Hacène Belbachir,
"Congruence Properties for the Delannoy Triangle
Coefficients", Journal of Integer Sequences 29 (2026),
Article 26.5.2, Lemma 12 (quoting Z.-W. Sun, Sci. China
Math. 57 (2014), Theorem 1.2(i)). -/
public theorem sum_generalizedCentralTrinomial_div_pow (p : ℕ)
    [Fact p.Prime] (hp2 : p ≠ 2) (b c m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    (∑ k ∈ Finset.range p,
        (MetaMathlibExt.generalizedCentralTrinomial b c k : ZMod p) * ((m : ZMod p)⁻¹) ^ k) =
      (legendreSym p ((m - b) ^ 2 - 4 * c) : ZMod p) := by
  let Q : (ZMod p)[X] := X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)
  let M : (ZMod p)[X] := C (m : ZMod p) * X
  let d : ZMod p := (b : ZMod p) - m
  have hshift : Q - M = X ^ 2 + C d * X + C (c : ZMod p) := by
    simp only [Q, M, d, map_sub]
    ring
  have hmonic : IsMonicOfDegree (Q - M) 2 := hshift ▸ isMonicOfDegree_add_add_two _ _
  have hm' : (m : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
  have hp := (Fact.out : p.Prime).one_lt
  -- Multiply by `Q - M` and use Frobenius to collapse the geometric sum.
  have hgeom : (∑ k ∈ range p, Q ^ k * M ^ (p - 1 - k)) = (Q - M) ^ (p - 1) := by
    have hne : Q - M ≠ 0 := hmonic.monic.ne_zero
    apply mul_right_cancel₀ hne
    rw [geom_sum₂_mul, ← sub_pow_char, ← pow_succ, Nat.sub_add_cancel hp.le]
  have hcast (k : ℕ) : (MetaMathlibExt.generalizedCentralTrinomial b c k : ZMod p) =
      (Q ^ k).coeff k := by
    unfold MetaMathlibExt.generalizedCentralTrinomial
    change Int.castRingHom (ZMod p) _ = _
    rw [← coeff_map]
    simp [Q]
  have hcoeff :
      (∑ k ∈ range p,
        (MetaMathlibExt.generalizedCentralTrinomial b c k : ZMod p) * ((m : ZMod p)⁻¹) ^ k) =
        ((Q - M) ^ (p - 1)).coeff (p - 1) := by
    rw [← hgeom, finsetSum_coeff]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ p - 1 := by have := mem_range.mp hk; omega
    rw [hcast, show M ^ (p - 1 - k) = C ((m : ZMod p) ^ (p - 1 - k)) * X ^ (p - 1 - k) by
      simp [M, mul_pow], ← mul_assoc, mul_comm (Q ^ k) (C _), mul_assoc, coeff_C_mul,
      coeff_mul_X_pow', ite_eq_left (by omega : p - 1 - k ≤ p - 1),
      show p - 1 - (p - 1 - k) = k by omega,
      pow_sub₀ _ hm' hk', ZMod.pow_card_sub_one_eq_one hm', one_mul, ← inv_pow, mul_comm]
  have heval := sum_eval_eq_neg_coeff_sub_one (hmonic.pow (p - 1))
  simp only [eval_pow, hshift, eval_add, eval_mul, eval_X, eval_C] at heval
  have hchar := sum_quadratic_pow d (c : ZMod p) hp2
  have hdisc : (↑((m - b) ^ 2 - 4 * c : ℤ) : ZMod p) = d ^ 2 - 4 * (c : ZMod p) := by
    push_cast
    simp only [d]
    ring
  rw [hcoeff, hshift, legendreSym, hdisc]
  exact neg_injective (sub_left_inj.mp (heval.symm.trans hchar))

end MathlibExt.NumberTheory.DelannoyTriangleWanted
