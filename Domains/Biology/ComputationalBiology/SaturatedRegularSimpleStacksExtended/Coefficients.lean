/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.LagrangeBurmannCoefficient
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coefficients of the stack series by Lagrange inversion

Let `R = ℚ⟦z⟧`. For power series `N, A : R⟦y⟧` with $N = 1 + AN$ and
$A = y z^2 (AN + s N^2)$, where $s = z + z^2$, the series `A` is the solution of
$A = y\,\Phi(A)$ for $\Phi(u) = z^2\bigl(u/(1-u) + s/(1-u)^2\bigr)$, and $N = 1/(1-A)$. Lagrange
inversion (`fps_lagrange_burmann_coeff'`) gives, for $K \ge 1$,

$$K\,[z^n y^K]\,A^m N^r = \sum_{t=0}^{K} \binom{K}{t}\Bigl(m\binom{K+2t+r-m-1}{t-m}
+ r\binom{K+2t+r-m-1}{t-m-1}\Bigr)\binom{t}{n-2K-t}.$$

## Main results

* `subst_geom_eq`: $1/(1-u)$ evaluated at `A` is `N`.
* `coeff_coeff_pow_mul_pow`: the coefficient formula above.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open PowerSeries

section Geom

variable {S : Type*} [CommRing S]

/-- The geometric series $1/(1-u) = \sum_n u^n$. -/
private noncomputable def geom : S⟦X⟧ := mk 1

/-- $\frac{1}{1-u}\cdot(1-u) = 1$. -/
private theorem geom_mul_one_sub : (geom : S⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one S

/-- Coefficients of the powers of the geometric series:
$[u^n]\,(1-u)^{-(d+1)} = \binom{d+n}{d}$. -/
private theorem coeff_geom_pow (d n : ℕ) :
    coeff n ((geom : S⟦X⟧) ^ (d + 1)) = ((d + n).choose d : S) := by
  rw [geom, mk_one_pow_eq_mk_choose_add, coeff_mk]

/-- The derivative of the geometric series: $(1/(1-u))' = 1/(1-u)^2$. -/
private theorem derivative_geom : d⁄dX (geom : S⟦X⟧) = geom ^ 2 := by
  ext n
  rw [coeff_derivative, coeff_geom_pow 1 n, geom, coeff_mk]
  simp [add_comm]

/-- Coefficients of $u^p\,(1-u)^{-(d+1)}$. -/
private theorem coeff_X_pow_mul_geom_pow (p d n : ℕ) :
    coeff n ((X : S⟦X⟧) ^ p * geom ^ (d + 1)) =
      if p ≤ n then (((d + (n - p)).choose d : ℕ) : S) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs
  · rw [coeff_geom_pow]
  · rfl

end Geom

/-- **The vertex variable $z$ of `ℚ⟦z⟧`.**

Source: derived here. -/
noncomputable abbrev zz : ℚ⟦X⟧ := X

/-- **The weight $s = z + z^2$ of a marked face (one or two free vertices).**

Source: derived here. -/
noncomputable def sz : ℚ⟦X⟧ := zz + zz ^ 2

/-- The Lagrange kernel $\Phi(u) = z^2\,\bigl(s/(1-u)^2 + u/(1-u)\bigr)$ over `ℚ⟦z⟧`. -/
private noncomputable def kernel : (ℚ⟦X⟧)⟦X⟧ := C (zz ^ 2) * (C sz * geom ^ 2 + X * geom)

/-- **Powers of the kernel.**
$\Phi^K = z^{2K}\sum_{t \le K}\binom{K}{t}s^t u^{K-t}(1-u)^{-(K+t)}$. -/
private theorem kernel_pow (K : ℕ) :
    kernel ^ K = ∑ t ∈ Finset.range (K + 1),
      C (zz ^ (2 * K) * sz ^ t * (K.choose t : ℚ⟦X⟧)) * (X ^ (K - t) * geom ^ (K + t)) := by
  rw [kernel, mul_pow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have hg : (geom : (ℚ⟦X⟧)⟦X⟧) ^ (K + t) = (geom ^ 2) ^ t * geom ^ (K - t) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hg, pow_mul]
  simp only [map_mul, map_pow, map_natCast]
  ring

variable {N A : (ℚ⟦X⟧)⟦X⟧}

/-- The constant coefficient of `A` vanishes when $A = y\,(\dots)$. -/
private theorem constantCoeff_eq_zero_of_eq_X_mul {B : (ℚ⟦X⟧)⟦X⟧} (hA : A = X * B) :
    constantCoeff A = 0 := by
  rw [hA, map_mul, constantCoeff_X, zero_mul]

/-- **The geometric series at `A`.** If $N = 1 + AN$ and $A(0) = 0$, then
$\frac{1}{1-u}$ evaluated at `A` is `N`. -/
private theorem subst_geom_eq (hN : N = 1 + A * N) (hA0 : constantCoeff A = 0) :
    subst A (geom : (ℚ⟦X⟧)⟦X⟧) = N := by
  have hs := HasSubst.of_constantCoeff_zero' hA0
  have hC : ∀ c : ℚ⟦X⟧, subst A (C c : (ℚ⟦X⟧)⟦X⟧) = C c := fun c => by
    rw [subst_C]
    rfl
  have h1 : subst A (geom : (ℚ⟦X⟧)⟦X⟧) * (1 - A) = 1 := by
    have := congrArg (subst A) (geom_mul_one_sub (S := ℚ⟦X⟧))
    rwa [subst_mul hs, subst_sub hs, subst_X hs, ← map_one C, hC] at this
  have h2 : N * (1 - A) = 1 := by
    linear_combination hN
  calc subst A (geom : (ℚ⟦X⟧)⟦X⟧)
      = subst A geom * (N * (1 - A)) := by rw [h2, mul_one]
    _ = N * (subst A geom * (1 - A)) := by ring
    _ = N := by rw [h1, mul_one]

/-- **`A` solves the Lagrange equation.** If $N = 1 + AN$ and $A = y z^2 (AN + sN^2)$, then
$A = y\,\Phi(A)$. -/
private theorem eq_X_mul_subst_kernel (hN : N = 1 + A * N)
    (hA : A = X * C (zz ^ 2) * (A * N + C sz * N ^ 2)) :
    A = X * subst A kernel := by
  have hA0 : constantCoeff A = 0 :=
    constantCoeff_eq_zero_of_eq_X_mul (B := C (zz ^ 2) * (A * N + C sz * N ^ 2))
      (hA.trans (mul_assoc _ _ _))
  have hs := HasSubst.of_constantCoeff_zero' hA0
  have hC : ∀ c : ℚ⟦X⟧, subst A (C c : (ℚ⟦X⟧)⟦X⟧) = C c := fun c => by
    rw [subst_C]
    rfl
  rw [kernel, subst_mul hs, subst_add hs, subst_mul hs, subst_mul hs, subst_pow hs, hC, hC,
    subst_geom_eq hN hA0, subst_X hs]
  conv_lhs => rw [hA]
  ring

/-- **The derivative of $u^m(1-u)^{-r}$.** -/
private theorem derivative_X_pow_mul_geom_pow (m r : ℕ) :
    d⁄dX ((X : (ℚ⟦X⟧)⟦X⟧) ^ m * geom ^ r) =
      C (m : ℚ⟦X⟧) * (X ^ (m - 1) * geom ^ r) + C (r : ℚ⟦X⟧) * (X ^ m * geom ^ (r + 1)) := by
  simp only [Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_geom, derivative_X]
  rcases r with _ | r
  · simp
  · rw [map_natCast, map_natCast, Nat.add_sub_cancel, pow_succ geom (r + 1), pow_two]
    ring

/-- **Coefficient of one summand of the Lagrange formula.**

Source: derived here. -/
noncomputable def termCoeff (K m r t : ℕ) : ℚ :=
  (K.choose t : ℚ) *
    ((m : ℚ) * (if m ≤ t then (((K + t + r - 1) + (t - m)).choose (K + t + r - 1) : ℚ) else 0) +
      (r : ℚ) * (if m + 1 ≤ t then (((K + t + r) + (t - m - 1)).choose (K + t + r) : ℚ) else 0))

/-- The coefficient $[u^{K-1}]$ of $(u^m(1-u)^{-r})'\,\Phi^K$ as a sum over `t`. -/
private theorem coeff_derivative_mul_kernel_pow {K : ℕ} (hK : 1 ≤ K) (m r : ℕ) :
    coeff (K - 1) (d⁄dX ((X : (ℚ⟦X⟧)⟦X⟧) ^ m * geom ^ r) * kernel ^ K) =
      ∑ t ∈ Finset.range (K + 1),
        zz ^ (2 * K) * sz ^ t * C (termCoeff K m r t) := by
  rw [derivative_X_pow_mul_geom_pow, kernel_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have e1 : (X : (ℚ⟦X⟧)⟦X⟧) ^ (m - 1) * geom ^ r * (X ^ (K - t) * geom ^ (K + t)) =
      X ^ (m - 1 + (K - t)) * geom ^ ((K + t + r - 1) + 1) := by
    rw [pow_add, show K + t + r - 1 + 1 = r + (K + t) by omega, pow_add]
    ring
  have e2 : (X : (ℚ⟦X⟧)⟦X⟧) ^ m * geom ^ (r + 1) * (X ^ (K - t) * geom ^ (K + t)) =
      X ^ (m + (K - t)) * geom ^ ((K + t + r) + 1) := by
    rw [pow_add, show K + t + r + 1 = r + 1 + (K + t) by omega, pow_add]
    ring
  have expand :
      (C (m : ℚ⟦X⟧) * (X ^ (m - 1) * geom ^ r) + C (r : ℚ⟦X⟧) * (X ^ m * geom ^ (r + 1))) *
      (C (zz ^ (2 * K) * sz ^ t * (K.choose t : ℚ⟦X⟧)) * (X ^ (K - t) * geom ^ (K + t))) =
      C (zz ^ (2 * K) * sz ^ t * (K.choose t : ℚ⟦X⟧) * m) *
          (X ^ (m - 1 + (K - t)) * geom ^ ((K + t + r - 1) + 1)) +
        C (zz ^ (2 * K) * sz ^ t * (K.choose t : ℚ⟦X⟧) * r) *
          (X ^ (m + (K - t)) * geom ^ ((K + t + r) + 1)) := by
    rw [← e1, ← e2]
    simp only [map_mul]
    ring
  rw [expand, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul_geom_pow,
    coeff_X_pow_mul_geom_pow, termCoeff]
  simp only [map_mul, map_add, map_natCast, apply_ite C, map_zero]
  have h2 : (if m + (K - t) ≤ K - 1 then
        ((((K + t + r) + (K - 1 - (m + (K - t)))).choose (K + t + r) : ℕ) : ℚ⟦X⟧) else 0) =
      if m + 1 ≤ t then ((((K + t + r) + (t - m - 1)).choose (K + t + r) : ℕ) : ℚ⟦X⟧)
        else 0 := by
    by_cases h : m + 1 ≤ t
    · rw [ite_eq_left (by omega), ite_eq_left h, show K - 1 - (m + (K - t)) = t - m - 1 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [h2]
  by_cases hm : m = 0
  · subst hm
    split_ifs <;> ring
  · have h1 : (if m - 1 + (K - t) ≤ K - 1 then
          ((((K + t + r - 1) + (K - 1 - (m - 1 + (K - t)))).choose (K + t + r - 1) : ℕ) :
            ℚ⟦X⟧) else 0) =
        if m ≤ t then ((((K + t + r - 1) + (t - m)).choose (K + t + r - 1) : ℕ) : ℚ⟦X⟧)
          else 0 := by
      by_cases h : m ≤ t
      · rw [ite_eq_left (by omega), ite_eq_left h, show K - 1 - (m - 1 + (K - t)) = t - m by omega]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [h1]
    ring

/-- Coefficients of $(1+z)^t$. -/
private theorem coeff_one_add_X_pow_rat (t j : ℕ) :
    coeff j ((1 + X : ℚ⟦X⟧) ^ t) = (t.choose j : ℚ) := by
  have h : ((1 + X : ℚ⟦X⟧) ^ t) = (((1 + Polynomial.X) ^ t : Polynomial ℚ) : ℚ⟦X⟧) := by
    push_cast
    rfl
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- **The vertex coefficients.** $[z^n]\,z^{2K}s^t = \binom{t}{n-2K-t}$, which is `0` when
$n < 2K + t$. -/
private theorem coeff_zz_pow_mul_sz_pow (K t n : ℕ) :
    coeff n (zz ^ (2 * K) * sz ^ t) =
      if 2 * K + t ≤ n then (t.choose (n - (2 * K + t)) : ℚ) else 0 := by
  have h : zz ^ (2 * K) * sz ^ t = X ^ (2 * K + t) * (1 + X) ^ t := by
    rw [sz, pow_add, show (zz + zz ^ 2) = zz * (1 + X) by ring, mul_pow]
    ring
  rw [h, coeff_X_pow_mul']
  split_ifs
  · rw [coeff_one_add_X_pow_rat]
  · rfl

/-- **Lagrange inversion for the stack series.** If $N = 1 + AN$ and
$A = y z^2 (AN + sN^2)$, then for $K \ge 1$,
$$[z^n y^K]\,A^m N^r = \frac{1}{K}\sum_{t=0}^{K} c_{K,m,r}(t)\binom{t}{n-2K-t},$$
with $c_{K,m,r}(t)$ = `termCoeff K m r t`.

Source: derived here from the Lagrange–Bürmann coefficient formula `fps_lagrange_burmann_coeff'`. -/
theorem coeff_coeff_pow_mul_pow (hN : N = 1 + A * N)
    (hA : A = X * C (zz ^ 2) * (A * N + C sz * N ^ 2)) {K : ℕ} (hK : 1 ≤ K) (m r n : ℕ) :
    coeff n (coeff K (A ^ m * N ^ r)) =
      1 / (K : ℚ) * ∑ t ∈ Finset.range (K + 1),
        termCoeff K m r t * (if 2 * K + t ≤ n then (t.choose (n - (2 * K + t)) : ℚ) else 0) := by
  have hA' := eq_X_mul_subst_kernel hN hA
  have hA0 : constantCoeff A = 0 := constantCoeff_eq_zero_of_eq_X_mul hA'
  have hs := HasSubst.of_constantCoeff_zero' hA0
  have hsub : A ^ m * N ^ r = subst A ((X : (ℚ⟦X⟧)⟦X⟧) ^ m * geom ^ r) := by
    rw [subst_mul hs, subst_pow hs, subst_pow hs, subst_X hs, subst_geom_eq hN hA0]
  have hL := fps_lagrange_burmann_coeff' A kernel ((X : (ℚ⟦X⟧)⟦X⟧) ^ m * geom ^ r) hA' K (by omega)
  rw [coeff_derivative_mul_kernel_pow hK, ← hsub] at hL
  have hKq : (K : ℚ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hc : coeff K (A ^ m * N ^ r) = C (1 / (K : ℚ)) * ((K : ℚ⟦X⟧) * coeff K (A ^ m * N ^ r)) := by
    rw [← mul_assoc, ← map_natCast (C (R := ℚ)) K, ← map_mul, one_div, inv_mul_cancel₀ hKq,
      map_one, one_mul]
  rw [hc, hL, coeff_C_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm, coeff_C_mul, coeff_zz_pow_mul_sz_pow, mul_comm]

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
