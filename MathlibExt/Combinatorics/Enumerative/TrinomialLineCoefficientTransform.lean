/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.NumberTheory.TrinomialCoefficient
import MathlibExt.Combinatorics.Enumerative.RiordanArraySum
import MathlibExt.Combinatorics.Enumerative.TrinomialCoefficientRationalSeries

/-!
# Sums of trinomial coefficients along lines

A positive power of `X` in the argument of `f` makes each row of the substitution depend on
only finitely many coefficients. In the first formula the row entries come from a rational
series; in the second they come from the addition law for formal binomial exponents.

## References

* Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of Integer
  Sequences 28 (2025), Article 25.3.5, §3, Theorem 7, Eqs. (13)–(14), p. 8.
  The proof rescales coefficients, inserts powers of the variable to align degrees, and uses
  the finite row action of a Riordan array (`riordan_array_sum_eq_coeff_subst`).
  Theorem 3, Eq. (10), pp. 5–6, supplies the rational series via `trinomialCoefficient_eq_coeff`.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Otmani/otmani10.pdf>
-/

open PowerSeries

namespace MetaMathlibExt

private theorem trinomialCoefficient_mul_pow_eq_shifted_coeff (n j : ℕ) (z : ℂ) :
    (trinomialCoefficient n j : ℂ) * z ^ (2 * n - j) =
      if j ≤ 2 * n then
        coeff (2 * n - j) ((1 - C z * X + C z ^ 2 * X ^ 2) ^ n *
          ((1 - C z * X) ^ (j + 1))⁻¹)
      else 0 := by
  let A : PowerSeries ℚ := 1 - X
  let Q : PowerSeries ℚ := 1 - X + X ^ 2
  have hshift : (trinomialCoefficient n j : ℚ) =
      if j ≤ 2 * n then coeff (2 * n - j) (Q ^ n * (A ^ (j + 1))⁻¹) else 0 := by
    rw [trinomialCoefficient_eq_coeff]
    change coeff (2 * n) (Q ^ n * A⁻¹ * (X * A⁻¹) ^ j) = _
    rw [mul_pow, show Q ^ n * A⁻¹ * (X ^ j * A⁻¹ ^ j) =
      X ^ j * (Q ^ n * A⁻¹ ^ (j + 1)) by rw [pow_succ']; ac_rfl,
      PowerSeries.inv_pow, coeff_X_pow_mul']
  split_ifs at hshift ⊢ with hj
  · let F := (rescale z).comp (PowerSeries.map (Rat.castHom ℂ))
    have hX : F X = C z * X := by simp [F, rescale_X]
    have hA : F A = 1 - C z * X := by simp [A, hX]
    have hQ : F Q = 1 - C z * X + C z ^ 2 * X ^ 2 := by
      simp [Q, hX, mul_pow]
    have hInv : F ((A ^ (j + 1))⁻¹) = ((1 - C z * X) ^ (j + 1))⁻¹ := by
      apply (eq_inv_iff_mul_eq_one (by simp)).mpr
      rw [← hA, ← map_pow, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp [A]), map_one]
    calc
      _ = coeff (2 * n - j) (F (Q ^ n * (A ^ (j + 1))⁻¹)) := by
        rw [show coeff (2 * n - j) (F (Q ^ n * (A ^ (j + 1))⁻¹)) =
          z ^ (2 * n - j) * (Rat.castHom ℂ) (coeff (2 * n - j) (Q ^ n * (A ^ (j + 1))⁻¹)) by
            simp only [F, RingHom.comp_apply, coeff_rescale, coeff_map], ← hshift, mul_comm]
        change _ = z ^ (2 * n - j) * (((trinomialCoefficient n j : ℚ) : ℂ))
        rw [Rat.cast_natCast]
      _ = _ := by rw [map_mul, map_pow, hQ, hInv]
  · have hz := congrArg (Rat.castHom ℂ) hshift
    change (((trinomialCoefficient n j : ℚ) : ℂ)) = ((0 : ℚ) : ℂ) at hz
    rw [Rat.cast_natCast, Rat.cast_zero] at hz
    rw [hz, zero_mul]

private theorem coeff_trinomial_line (n x a b k : ℕ) (hab : 2 * a < b) (z : ℂ) :
    let A : PowerSeries ℂ := 1 - C z * X
    let Q : PowerSeries ℂ := 1 - C z * X + C z ^ 2 * X ^ 2
    coeff (2 * n) (Q ^ n * X ^ x * (A ^ (x + 1))⁻¹ *
      (X ^ (b - 2 * a) * Q ^ a * (A ^ b)⁻¹) ^ k) =
        (trinomialCoefficient (n + a * k) (x + b * k) : ℂ) *
          z ^ (2 * (n + a * k) - (x + b * k)) := by
  intro A Q
  have hseries : Q ^ n * X ^ x * (A ^ (x + 1))⁻¹ *
      (X ^ (b - 2 * a) * Q ^ a * (A ^ b)⁻¹) ^ k =
        X ^ (x + (b - 2 * a) * k) * (Q ^ (n + a * k) * (A ^ (x + b * k + 1))⁻¹) := by
    simp only [← PowerSeries.inv_pow]
    simp only [mul_pow, ← pow_mul, pow_add]
    ac_rfl
  have hstep : (b - 2 * a) * k + 2 * (a * k) = b * k := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel hab.le]
  have hbalance : 2 * n + (x + b * k) = 2 * (n + a * k) + (x + (b - 2 * a) * k) := by
    rw [Nat.mul_add]
    omega
  rw [hseries, coeff_X_pow_mul', trinomialCoefficient_mul_pow_eq_shifted_coeff]
  by_cases h : x + (b - 2 * a) * k ≤ 2 * n
  · rw [ite_eq_left h, ite_eq_left (by omega), show 2 * n - (x + (b - 2 * a) * k) =
      2 * (n + a * k) - (x + b * k) by omega]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **Sums of trinomial coefficients along lines by coefficient extraction.** Write $[t^j]\,g$
for the coefficient of $t^j$ in a power series $g$, and $f_k = [t^k]\,f$. For $n \in \mathbb{N}$
let $\binom{n}{j}_2 = [t^j]\,(1+t+t^2)^n$ be the trinomial coefficient. For complex $u$ and $z$
let $(1 + zt + z^2t^2)^u$ be the binomial series $\sum_{i \ge 0} \binom{u}{i} (zt + z^2t^2)^i$,
and for complex $u$ let $\binom{u}{j}_2 = [t^j]\,(1+t+t^2)^u$. Let $n, x, a, b, m, c$ be natural
numbers with $2a < b$ and $c > 0$, let $y, z \in \mathbb{C}$, let $a'$ be an integer and let
$f \in \mathbb{C}[[t]]$. Then
$$\sum_{k=0}^{2n} \binom{n+ak}{x+bk}_2 z^{2(n+ak)-(x+bk)} f_k =
[t^{2n}]\, (1-zt+z^2t^2)^n \frac{t^x}{(1-zt)^{x+1}}\,
f\!\left(\frac{t^{b-2a} (1-zt+z^2t^2)^a}{(1-zt)^b}\right),$$
where a term with $x + bk > 2(n+ak)$ is $0$ because its trinomial coefficient is, and
$$\sum_{k=0}^{\lfloor m/c \rfloor} \binom{y+a'k}{m-ck}_2 z^{m-ck} f_k =
[t^m]\, (1+zt+z^2t^2)^y\, f\big(t^c (1+zt+z^2t^2)^{a'}\big).$$

The paper allows integers $x$ and $a$ in the first identity and obtains the second as the case
$b = -c < 0$; $\binom{u}{j}_2$ for complex $u$ is Comtet's extension (the paper's Eq. (8)).

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 7 (`jis-2025-25.3.5-thm-7`). -/
public theorem sum_trinomialCoefficient_mul_coeff_eq_coeff_subst (n x a b m c : ℕ)
    (hab : 2 * a < b) (hc : 0 < c) (y z : ℂ) (a' : ℤ) (f : PowerSeries ℂ) :
    let E : ℂ → ℕ → ℂ := fun u j =>
      coeff j ((PowerSeries.binomialSeries ℂ u).subst (X + X ^ 2 : PowerSeries ℂ))
    let P : ℂ → PowerSeries ℂ := fun u =>
      (PowerSeries.binomialSeries ℂ u).subst (C z * X + C z ^ 2 * X ^ 2)
    ∑ k ∈ Finset.range (2 * n + 1), (trinomialCoefficient (n + a * k) (x + b * k) : ℂ) *
          z ^ (2 * (n + a * k) - (x + b * k)) * coeff k f =
        coeff (2 * n) ((1 - C z * X + C z ^ 2 * X ^ 2) ^ n * X ^ x *
          ((1 - C z * X) ^ (x + 1))⁻¹ * f.subst (X ^ (b - 2 * a) *
            (1 - C z * X + C z ^ 2 * X ^ 2) ^ a * ((1 - C z * X) ^ b)⁻¹)) ∧
      ∑ k ∈ Finset.range (m / c + 1), E (y + a' * k) (m - c * k) * z ^ (m - c * k) * coeff k f =
        coeff m (P y * f.subst (X ^ c * P a')) := by
  intro E P
  constructor
  · have hh : constantCoeff (X ^ (b - 2 * a) * (1 - C z * X + C z ^ 2 * X ^ 2) ^ a *
        ((1 - C z * X) ^ b)⁻¹ : PowerSeries ℂ) = 0 := by
      simp [zero_pow (Nat.sub_ne_zero_of_lt hab)]
    rw [← riordan_array_sum_eq_coeff_subst _ _ _ hh]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_trinomial_line n x a b k hab z]
  · let T : PowerSeries ℂ := C z * X + C z ^ 2 * X ^ 2
    have hT : HasSubst T := .of_constantCoeff_zero' (by simp [T])
    have hP_add (u v : ℂ) : P (u + v) = P u * P v := by
      change (binomialSeries ℂ (u + v)).subst T = _
      rw [binomialSeries_add, subst_mul hT]
    have hP_mul (k : ℕ) : P ((a' : ℂ) * k) = P a' ^ k := by
      induction k with
      | zero => simp [P, ← coe_substAlgHom hT, T]
      | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, hP_add, ih, pow_succ]
    have hscale (u : ℂ) (j : ℕ) : E u j * z ^ j = coeff j (P u) := by
      have hX : HasSubst (z • (X : PowerSeries ℂ)) := .of_constantCoeff_zero' (by simp)
      have hU : HasSubst (X + X ^ 2 : PowerSeries ℂ) := .of_constantCoeff_zero' (by simp)
      have hscaled : (X + X ^ 2 : PowerSeries ℂ).subst (z • (X : PowerSeries ℂ)) = T := by
        rw [← rescale_eq_subst, map_add, map_pow, rescale_X, mul_pow]
      rw [show P u = rescale z ((binomialSeries ℂ u).subst (X + X ^ 2 : PowerSeries ℂ)) by
        rw [rescale_eq_subst, subst_comp_subst_apply hU hX, hscaled], coeff_rescale, mul_comm]
    let h : PowerSeries ℂ := X ^ c * P a'
    have hh : constantCoeff h = 0 := by simp [h, zero_pow hc.ne']
    rw [← riordan_array_sum_eq_coeff_subst _ _ _ hh]
    have hterm (k : ℕ) : coeff m (P y * h ^ k) =
        if c * k ≤ m then coeff (m - c * k) (P (y + a' * k)) else 0 := by
      simp only [h, mul_pow, ← pow_mul, mul_left_comm (P y), ← hP_mul, ← hP_add,
        coeff_X_pow_mul']
    have hle (k : ℕ) : c * k ≤ m ↔ k ∈ Finset.range (m / c + 1) := by
      rw [mul_comm, ← Nat.le_div_iff_mul_le hc, Finset.mem_range, Nat.lt_succ_iff]
    refine Finset.sum_subset_zero_on_sdiff
      (Finset.range_subset_range.mpr (Nat.succ_le_succ (Nat.div_le_self m c))) ?_ ?_
    · intro k hk
      rw [hterm, ite_eq_right (mt (hle k).mp (Finset.mem_sdiff.mp hk).2), zero_mul]
    · intro k hk
      rw [hterm, ite_eq_left ((hle k).mpr hk), hscale]

end MetaMathlibExt
