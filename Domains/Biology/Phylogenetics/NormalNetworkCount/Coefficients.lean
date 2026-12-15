/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coefficients of the generating functions of normal networks with few reticulations

For $k = 1, 2, 3$ the exponential generating function $F$ of the vertex-labelled normal networks
with $k$ reticulation vertices has the shape
$$F(z) = z\,\frac{\tilde a_k(z^2) - \tilde b_k(z^2)\sqrt{1 - 2z^2}}{(1 - 2z^2)^{2k - 1/2}}.$$
This module extracts the odd coefficients of $F$ from that identity, written in the ring of formal
power series over $\mathbb Q$ as $F \cdot S^{4k-1} = X\,(\tilde a_k(X^2) - \tilde b_k(X^2)\,S)$,
where $S$ is the formal square root `sqrtSeries` of $1 - 2X^2$. The closed forms are those of
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.vertexLabelledNormalCount_eq`,
divided by $(2n+1)!$. Nothing here is about networks.

The proof shows that $R = \sum_j \binom{2j}{j} (X^2/2)^j$ satisfies $(1 - 2X^2) R^2 = 1$ and
$S = (1 - 2X^2) R$, by comparing formal derivatives. Then $R S = 1$, so
$F = X\,(\tilde a_k(X^2)\,R^{4k-1} - \tilde b_k(X^2)\,R^{4k-2})$, and the coefficients of the
powers of $R$ are central binomial coefficients or powers of two times ratios of rising factorials.

## Main declarations

* `sqrtOneSubTwoCoeff` and `sqrtSeries`: the coefficients of $\sqrt{1 - 2x}$ and the series
  $\sqrt{1 - 2X^2}$;
* `sqrtSeries_sq`: `sqrtSeries ^ 2 = 1 - 2 * X ^ 2`;
* `coeff_of_eq_one`, `coeff_of_eq_two`, `coeff_of_eq_three`: the coefficient of $X^{2n+1}$ in $F$
  for $k = 1, 2, 3$.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
  <https://doi.org/10.48550/arXiv.2006.15784>, Theorem 2 (the generating functions) and
  Theorem 4 (the coefficients).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

open PowerSeries

-- The coefficients of `√(1 - 2x)`: `-(2j choose j) / ((2j - 1) 2^j)`.
noncomputable def sqrtOneSubTwoCoeff (j : ℕ) : ℚ :=
  -((2 * j).choose j : ℚ) / ((2 * j - 1 : ℚ) * 2 ^ j)

-- The power series `√(1 - 2X²) = ∑ⱼ sqrtOneSubTwoCoeff j X^(2j)`.
noncomputable def sqrtSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then sqrtOneSubTwoCoeff (n / 2) else 0

/-! ### Even power series -/

-- The power series `∑ⱼ a j X^(2j)`.
private noncomputable def evenSeries (a : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then a (n / 2) else 0

-- The sequence shifted one place to the right, so that `X² ∑ⱼ a j X^(2j)` is its even series.
private def shift (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => a j

@[simp] private lemma shift_zero (a : ℕ → ℚ) : shift a 0 = 0 := rfl

@[simp] private lemma shift_succ (a : ℕ → ℚ) (j : ℕ) : shift a (j + 1) = a j := rfl

@[simp] private lemma coeff_evenSeries_two_mul (a : ℕ → ℚ) (j : ℕ) :
    coeff (2 * j) (evenSeries a) = a j := by
  simp [evenSeries]

@[simp] private lemma coeff_evenSeries_two_mul_add_one (a : ℕ → ℚ) (j : ℕ) :
    coeff (2 * j + 1) (evenSeries a) = 0 := by
  simp [evenSeries]

private lemma eq_evenSeries {f : PowerSeries ℚ} {a : ℕ → ℚ}
    (h0 : ∀ j, coeff (2 * j) f = a j) (h1 : ∀ j, coeff (2 * j + 1) f = 0) :
    f = evenSeries a := by
  ext n
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [h0]
  · simp [h1]

private lemma evenSeries_add (a b : ℕ → ℚ) :
    evenSeries a + evenSeries b = evenSeries fun j => a j + b j :=
  eq_evenSeries (by simp) (by simp)

private lemma evenSeries_sub (a b : ℕ → ℚ) :
    evenSeries a - evenSeries b = evenSeries fun j => a j - b j :=
  eq_evenSeries (by simp) (by simp)

private lemma evenSeries_neg (a : ℕ → ℚ) : -evenSeries a = evenSeries fun j => -a j :=
  eq_evenSeries (by simp) (by simp)

private lemma C_mul_evenSeries (c : ℚ) (a : ℕ → ℚ) :
    C c * evenSeries a = evenSeries fun j => c * a j :=
  eq_evenSeries (by simp) (by simp)

private lemma ofNat_mul_evenSeries (c : ℕ) [c.AtLeastTwo] (a : ℕ → ℚ) :
    (no_index (OfNat.ofNat c) : PowerSeries ℚ) * evenSeries a =
      evenSeries fun j => OfNat.ofNat c * a j := by
  rw [← C_mul_evenSeries, map_ofNat]

private lemma X_sq_mul_evenSeries (a : ℕ → ℚ) : X ^ 2 * evenSeries a = evenSeries (shift a) := by
  refine eq_evenSeries (fun j => ?_) (fun j => ?_)
  · rw [coeff_X_pow_mul']
    rcases j with _ | j
    · simp
    · rw [ite_eq_left (by omega), show 2 * (j + 1) - 2 = 2 * j by omega]
      simp
  · rw [coeff_X_pow_mul']
    rcases j with _ | j
    · simp
    · rw [ite_eq_left (by omega), show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega]
      simp

private lemma X_sq_pow_succ_mul (i : ℕ) (f : PowerSeries ℚ) :
    (X ^ 2) ^ (i + 1) * f = X ^ 2 * ((X ^ 2) ^ i * f) := by
  ring

private lemma one_eq_evenSeries :
    (1 : PowerSeries ℚ) = evenSeries fun j => if j = 0 then 1 else 0 := by
  refine eq_evenSeries (fun j => ?_) (fun j => ?_) <;> simp [coeff_one]

private lemma X_mul_derivative_evenSeries (a : ℕ → ℚ) :
    X * d⁄dX (evenSeries a) = evenSeries fun j => 2 * j * a j := by
  refine eq_evenSeries (fun j => ?_) (fun j => ?_)
  · rcases j with _ | j
    · simp
    · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, coeff_succ_X_mul, coeff_derivative,
        show 2 * j + 1 + 1 = 2 * (j + 1) by ring, coeff_evenSeries_two_mul]
      push_cast
      ring
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_evenSeries_two_mul_add_one, zero_mul]

private lemma P_mul_evenSeries (a : ℕ → ℚ) :
    (1 - 2 * X ^ 2 : PowerSeries ℚ) * evenSeries a =
      evenSeries fun j => a j - 2 * shift a j := by
  rw [sub_mul, one_mul, mul_assoc, X_sq_mul_evenSeries, ofNat_mul_evenSeries, evenSeries_sub]

private lemma constantCoeff_evenSeries (a : ℕ → ℚ) : constantCoeff (evenSeries a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 from rfl,
    coeff_evenSeries_two_mul]

/-! ### The inverse square root -/

-- `centralBinom j / 2 ^ j`, the coefficients of `1 / √(1 - 2y)`.
private noncomputable def invSqrtCoeff (j : ℕ) : ℚ := (j.centralBinom : ℚ) / 2 ^ j

@[simp] private lemma invSqrtCoeff_zero : invSqrtCoeff 0 = 1 := by
  simp [invSqrtCoeff]

private lemma cast_centralBinom_succ (n : ℕ) :
    ((n + 1).centralBinom : ℚ) = 2 * (2 * n + 1) / (n + 1) * n.centralBinom := by
  have h : ((n + 1 : ℕ) : ℚ) * ((n + 1).centralBinom : ℚ) =
      2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  field_simp
  push_cast at h
  linear_combination h

private lemma invSqrtCoeff_succ (n : ℕ) :
    invSqrtCoeff (n + 1) = (2 * n + 1) / (n + 1) * invSqrtCoeff n := by
  rw [invSqrtCoeff, invSqrtCoeff, cast_centralBinom_succ, pow_succ]
  field_simp

private lemma zpow_neg_mul_choose (n : ℕ) :
    (2 : ℚ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℚ) = invSqrtCoeff n := by
  rw [invSqrtCoeff, Nat.centralBinom_eq_two_mul_choose, zpow_neg, zpow_natCast, inv_mul_eq_div]

private lemma sqrtSeries_eq : sqrtSeries = (1 - 2 * X ^ 2) * evenSeries invSqrtCoeff := by
  rw [P_mul_evenSeries]
  refine congrArg PowerSeries.mk (funext fun n => ?_)
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [← two_mul, Nat.mul_div_cancel_left _ two_pos]
    dsimp only
    rcases j with _ | j
    · simp [sqrtOneSubTwoCoeff]
    · rw [shift_succ, invSqrtCoeff_succ, sqrtOneSubTwoCoeff,
        ← Nat.centralBinom_eq_two_mul_choose, cast_centralBinom_succ, invSqrtCoeff]
      push_cast
      rw [show (2 * ((j : ℚ) + 1) - 1) = 2 * j + 1 by ring]
      have : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
  · rfl

private lemma invSqrt_ode :
    (1 - 2 * X ^ 2 : PowerSeries ℚ) * (X * d⁄dX (evenSeries invSqrtCoeff)) =
      2 * X ^ 2 * evenSeries invSqrtCoeff := by
  rw [X_mul_derivative_evenSeries, P_mul_evenSeries, mul_assoc, X_sq_mul_evenSeries,
    ofNat_mul_evenSeries]
  refine congrArg evenSeries (funext fun j => ?_)
  rcases j with _ | j
  · simp
  · rw [shift_succ, shift_succ, invSqrtCoeff_succ]
    push_cast
    field_simp
    ring

private lemma P_mul_invSqrt_sq :
    (1 - 2 * X ^ 2 : PowerSeries ℚ) * evenSeries invSqrtCoeff ^ 2 = 1 := by
  set R := evenSeries invSqrtCoeff with hR
  have hP : d⁄dX (1 - 2 * X ^ 2 : PowerSeries ℚ) = -(4 * X) := by
    rw [map_sub, derivative_one, ← map_ofNat C 2, derivative_C_mul_X_sq]
    rw [show (4 : PowerSeries ℚ) = C 4 from (map_ofNat C 4).symm]
    norm_num
  have hD : X * d⁄dX ((1 - 2 * X ^ 2 : PowerSeries ℚ) * R ^ 2) = 0 := by
    rw [Derivation.leibniz, derivative_pow, hP, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 2 - 1 = 1 from rfl, pow_one]
    have h := invSqrt_ode
    rw [← hR] at h
    linear_combination (2 * R) * h
  have hD' : d⁄dX ((1 - 2 * X ^ 2 : PowerSeries ℚ) * R ^ 2) = d⁄dX 1 := by
    rw [derivative_one]
    exact (mul_eq_zero.mp hD).resolve_left X_ne_zero
  refine derivative.ext hD' ?_
  simp [hR, constantCoeff_evenSeries, invSqrtCoeff]

private lemma invSqrt_mul_sqrtSeries : evenSeries invSqrtCoeff * sqrtSeries = 1 := by
  rw [sqrtSeries_eq]
  linear_combination P_mul_invSqrt_sq

-- The square of `sqrtSeries`. The power series `sqrtSeries` is a square root of $1 - 2X^2$.
theorem sqrtSeries_sq : sqrtSeries ^ 2 = 1 - 2 * PowerSeries.X ^ 2 := by
  rw [sqrtSeries_eq]
  linear_combination (1 - 2 * X ^ 2 : PowerSeries ℚ) * P_mul_invSqrt_sq

/-! ### Powers of the inverse square root -/

-- `∏_{i < m} (x + i + c) / (i + c)`, a ratio of rising factorials.
private noncomputable def risingRatio (c x : ℚ) (m : ℕ) : ℚ :=
  ∏ i ∈ Finset.range m, (x + i + c) / (i + c)

private lemma risingRatio_succ (c x : ℚ) (m : ℕ) :
    risingRatio c x (m + 1) = risingRatio c x m * ((x + m + c) / (m + c)) :=
  Finset.prod_range_succ _ _

private lemma risingRatio_zero_left {c : ℚ} (hc : 0 < c) (m : ℕ) : risingRatio c 0 m = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  rw [zero_add, div_self (by positivity)]

private lemma risingRatio_shift (c x : ℚ) (m : ℕ) :
    risingRatio c x m * (x + m + c) = risingRatio c (x + 1) m * (x + c) := by
  induction m with
  | zero => simp [risingRatio]
  | succ m ih =>
    rw [risingRatio_succ, risingRatio_succ]
    push_cast
    linear_combination (x + m + 1 + c) / (m + c) * ih

-- `(j + m choose m) 2 ^ j`, the coefficients of `(1 - 2y) ^ (-(m + 1))`.
private noncomputable def invPowCoeff (m j : ℕ) : ℚ := 2 ^ j * risingRatio 1 j m

-- The coefficients of `(1 - 2y) ^ (-(m + 1 / 2))`.
private noncomputable def invPowSqrtCoeff (m j : ℕ) : ℚ :=
  invSqrtCoeff j * risingRatio (1 / 2) j m

private lemma P_mul_invPow_zero :
    (1 - 2 * X ^ 2 : PowerSeries ℚ) * evenSeries (invPowCoeff 0) = 1 := by
  rw [P_mul_evenSeries, one_eq_evenSeries]
  refine congrArg evenSeries (funext fun j => ?_)
  rcases j with _ | j
  · simp [invPowCoeff, risingRatio]
  · rw [ite_eq_right (Nat.succ_ne_zero j)]
    simp only [invPowCoeff, risingRatio, Finset.prod_range_zero, shift_succ, pow_succ]
    ring

private lemma P_mul_invPow_succ (m : ℕ) :
    (1 - 2 * X ^ 2 : PowerSeries ℚ) * evenSeries (invPowCoeff (m + 1)) =
      evenSeries (invPowCoeff m) := by
  rw [P_mul_evenSeries]
  refine congrArg evenSeries (funext fun j => ?_)
  rcases j with _ | j
  · simp [invPowCoeff, risingRatio_zero_left one_pos]
  · rw [shift_succ, invPowCoeff, invPowCoeff, invPowCoeff, risingRatio_succ, risingRatio_succ]
    have h := risingRatio_shift 1 j m
    push_cast at h ⊢
    have : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    rw [pow_succ]
    linear_combination (-2 * 2 ^ j) * h

private lemma P_mul_invPowSqrt_succ (m : ℕ) :
    (1 - 2 * X ^ 2 : PowerSeries ℚ) * evenSeries (invPowSqrtCoeff (m + 1)) =
      evenSeries (invPowSqrtCoeff m) := by
  rw [P_mul_evenSeries]
  refine congrArg evenSeries (funext fun j => ?_)
  rcases j with _ | j
  · simp only [shift_zero, invPowSqrtCoeff, Nat.cast_zero,
      risingRatio_zero_left (c := 1 / 2) (by norm_num)]
    ring
  · rw [shift_succ, invPowSqrtCoeff, invPowSqrtCoeff, invPowSqrtCoeff, risingRatio_succ,
      risingRatio_succ, invSqrtCoeff_succ]
    have h := risingRatio_shift (1 / 2) j m
    push_cast at h ⊢
    have : (m : ℚ) + 1 / 2 ≠ 0 := by positivity
    have : (j : ℚ) + 1 ≠ 0 := by positivity
    linear_combination (norm := (field_simp; ring)) (-2 * invSqrtCoeff j / (m + 1 / 2)) * h

private lemma eq_mul_invSqrt_sq {f g : PowerSeries ℚ}
    (h : (1 - 2 * X ^ 2 : PowerSeries ℚ) * f = g) :
    f = g * evenSeries invSqrtCoeff ^ 2 := by
  rw [← h]
  linear_combination (-f) * P_mul_invSqrt_sq

private lemma invSqrt_pow_even (m : ℕ) :
    evenSeries invSqrtCoeff ^ (2 * m + 2) = evenSeries (invPowCoeff m) := by
  induction m with
  | zero =>
    rw [eq_mul_invSqrt_sq P_mul_invPow_zero]
    ring
  | succ m ih =>
    rw [eq_mul_invSqrt_sq (P_mul_invPow_succ m), ← ih]
    ring

private lemma invSqrt_pow_odd (m : ℕ) :
    evenSeries invSqrtCoeff ^ (2 * m + 1) = evenSeries (invPowSqrtCoeff m) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add, pow_one]
    refine congrArg evenSeries (funext fun j => ?_)
    simp [invPowSqrtCoeff, risingRatio]
  | succ m ih =>
    rw [eq_mul_invSqrt_sq (P_mul_invPowSqrt_succ m), ← ih]
    ring

/-! ### The coefficients -/

-- Dividing by `sqrtSeries ^ (2m + 3)` is multiplying by powers of the inverse square root.
private lemma eq_of_mul_sqrtSeries_pow {F A B : PowerSeries ℚ} (m : ℕ)
    (hF : F * sqrtSeries ^ (2 * m + 3) = X * (A - B * sqrtSeries)) :
    F = X * (A * evenSeries (invPowSqrtCoeff (m + 1)) - B * evenSeries (invPowCoeff m)) := by
  set R := evenSeries invSqrtCoeff
  have hRS : R * sqrtSeries = 1 := invSqrt_mul_sqrtSeries
  rw [← invSqrt_pow_odd, ← invSqrt_pow_even]
  calc F = F * (R * sqrtSeries) ^ (2 * m + 3) := by rw [hRS, one_pow, mul_one]
    _ = F * sqrtSeries ^ (2 * m + 3) * R ^ (2 * (m + 1) + 1) := by ring
    _ = X * (A - B * sqrtSeries) * R ^ (2 * (m + 1) + 1) := by rw [hF]
    _ = X * (A * R ^ (2 * (m + 1) + 1) - B * R ^ (2 * m + 2)) := by
      linear_combination (-(X * B * R ^ (2 * m + 2))) * hRS

-- Coefficients for one reticulation. If $F \cdot S^3 = X\,((2 - 3X^2) - (2 - X^2) S)$ with $S$
-- the square root `sqrtSeries` of $1 - 2X^2$, then for $n \ge 1$ the coefficient of $X^{2n+1}$ in
-- $F$ is $2^{-n}\binom{2n}{n}(n + 2) - \tfrac32\,2^n$.
theorem coeff_of_eq_one (F : PowerSeries ℚ)
    (hF : F * sqrtSeries ^ 3 = X * ((2 - 3 * X ^ 2) - (2 - X ^ 2) * sqrtSeries))
    (n : ℕ) (hn : 1 ≤ n) :
    coeff (2 * n + 1) F =
      (2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * (n + 2) - 2 ^ n * (3 / 2) := by
  rw [eq_of_mul_sqrtSeries_pow 0 hF, coeff_succ_X_mul]
  simp only [sub_mul, mul_assoc, X_sq_mul_evenSeries, ofNat_mul_evenSeries, evenSeries_sub,
    coeff_evenSeries_two_mul, zpow_neg_mul_choose]
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  simp only [shift_succ, invPowSqrtCoeff, invPowCoeff, risingRatio, Finset.prod_range_succ,
    Finset.prod_range_zero, invSqrtCoeff_succ, pow_succ]
  push_cast
  field_simp
  ring

-- Coefficients for two reticulations. If $F \cdot S^7 = X\,(a(X^2) - b(X^2) S)$ with $S$ the
-- square root `sqrtSeries` of $1 - 2X^2$, $a(y) = 11y^4 - 66y^3 + 50y^2 - 8y$ and $b(y) = -28y^3
-- + 42y^2 - 8y$, then for $n \ge 1$ the coefficient of $X^{2n+1}$ in $F$ is
-- $2^{-n}\binom{2n}{n}\frac{n(3n-7)(n^2+9n-4)}{3(2n-1)} - 2^n\,\tfrac12(n+1)(3n-7)$.
theorem coeff_of_eq_two (F : PowerSeries ℚ)
    (hF : F * sqrtSeries ^ 7 =
      X * ((11 * (X ^ 2) ^ 4 - 66 * (X ^ 2) ^ 3 + 50 * (X ^ 2) ^ 2 - 8 * X ^ 2) -
        (-28 * (X ^ 2) ^ 3 + 42 * (X ^ 2) ^ 2 - 8 * X ^ 2) * sqrtSeries))
    (n : ℕ) (hn : 1 ≤ n) :
    coeff (2 * n + 1) F =
      (2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
          ((n * (3 * n - 7) * (n ^ 2 + 9 * n - 4)) / (3 * (2 * n - 1))) -
        2 ^ n * ((1 / 2) * (n + 1) * (3 * n - 7)) := by
  rw [eq_of_mul_sqrtSeries_pow 2 hF, coeff_succ_X_mul]
  simp only [sub_mul, add_mul, neg_mul, mul_assoc, one_mul, pow_zero, X_sq_pow_succ_mul,
    X_sq_mul_evenSeries, ofNat_mul_evenSeries, evenSeries_sub, evenSeries_add, evenSeries_neg,
    coeff_evenSeries_two_mul, zpow_neg_mul_choose]
  obtain h | ⟨N, rfl⟩ : n < 4 ∨ ∃ N, n = N + 4 := by
    rcases Nat.lt_or_ge n 4 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨n - 4, by omega⟩
  · interval_cases n <;>
    · simp only [shift_succ, shift_zero, invPowSqrtCoeff, invPowCoeff, risingRatio,
        Finset.prod_range_succ, Finset.prod_range_zero, invSqrtCoeff_succ, invSqrtCoeff_zero]
      norm_num
  · simp only [shift_succ, invPowSqrtCoeff, invPowCoeff, risingRatio, Finset.prod_range_succ,
      Finset.prod_range_zero, invSqrtCoeff_succ, pow_succ]
    push_cast
    have h1 : (2 * ((N : ℚ) + 4) - 1) ≠ 0 :=
      ne_of_gt (by linarith [(N.cast_nonneg : (0 : ℚ) ≤ N)])
    field_simp
    ring

-- Coefficients for three reticulations. If $F \cdot S^{11} = X\,(a(X^2) - b(X^2) S)$ with $S$ the
-- square root `sqrtSeries` of $1 - 2X^2$, $a(y) = 877y^6 - 3065y^5 + 2392y^4 - 628y^3 + 64y^2$
-- and $b(y) = 110y^6 - 1455y^5 + 1860y^4 - 564y^3 + 64y^2$, then for $n \ge 2$ the coefficient of
-- $X^{2n+1}$ in $F$ is $2^{-n}\binom{2n}{n}\frac{n(n-1)(n^4 + 15n^3 - 158n^2 + 324n +
-- 40)}{3(2n-1)} - 2^n\,\tfrac1{192}(144n^4 - 751n^3 - 1089n^2 + 9106n - 7080)$.
theorem coeff_of_eq_three (F : PowerSeries ℚ)
    (hF : F * sqrtSeries ^ 11 =
      X * ((877 * (X ^ 2) ^ 6 - 3065 * (X ^ 2) ^ 5 + 2392 * (X ^ 2) ^ 4 - 628 * (X ^ 2) ^ 3 +
            64 * (X ^ 2) ^ 2) -
        (110 * (X ^ 2) ^ 6 - 1455 * (X ^ 2) ^ 5 + 1860 * (X ^ 2) ^ 4 - 564 * (X ^ 2) ^ 3 +
            64 * (X ^ 2) ^ 2) * sqrtSeries))
    (n : ℕ) (hn : 2 ≤ n) :
    coeff (2 * n + 1) F =
      (2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
          ((n * (n - 1) * (n ^ 4 + 15 * n ^ 3 - 158 * n ^ 2 + 324 * n + 40)) /
            (3 * (2 * n - 1))) -
        2 ^ n * ((1 / 192) * (144 * n ^ 4 - 751 * n ^ 3 - 1089 * n ^ 2 + 9106 * n - 7080)) := by
  rw [eq_of_mul_sqrtSeries_pow 4 hF, coeff_succ_X_mul]
  simp only [sub_mul, add_mul, mul_assoc, X_sq_pow_succ_mul, pow_zero, one_mul,
    X_sq_mul_evenSeries, ofNat_mul_evenSeries, evenSeries_sub, evenSeries_add,
    coeff_evenSeries_two_mul, zpow_neg_mul_choose]
  obtain h | ⟨N, rfl⟩ : n < 6 ∨ ∃ N, n = N + 6 := by
    rcases Nat.lt_or_ge n 6 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨n - 6, by omega⟩
  · interval_cases n <;>
    · simp only [shift_succ, shift_zero, invPowSqrtCoeff, invPowCoeff, risingRatio,
        Finset.prod_range_succ, Finset.prod_range_zero, invSqrtCoeff_succ, invSqrtCoeff_zero]
      norm_num
  · simp only [shift_succ, invPowSqrtCoeff, invPowCoeff, risingRatio, Finset.prod_range_succ,
      Finset.prod_range_zero, invSqrtCoeff_succ, pow_succ]
    push_cast
    have h1 : (2 * ((N : ℚ) + 6) - 1) ≠ 0 :=
      ne_of_gt (by linarith [(N.cast_nonneg : (0 : ℚ) ≤ N)])
    field_simp
    ring

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
