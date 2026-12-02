/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Monic
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerIdeal
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Ideal.BigOperators

/-!
# Deep congruences for Newton power sums

For a monic polynomial `P`, let `F` be its signed coefficient series, with constant term one.
Newton's recurrence identifies the coefficient of degree `n ≥ 1` in `-X F'/F` with the `n`th
power sum of `P`.

Suppose `P` and `Q` are monic and their elementary symmetric coefficients agree modulo a
divided-power ideal `I` in degrees `1` through `N`, where `N ≥ 1`. Then the quotient of the
signed coefficient series of `Q` by that of `P` has constant term one and coefficients in `I`
in degrees `1` through `N`. Multiplication by successive factors `1 - a X^k`, with `a ∈ I`,
clears these coefficients in order. For each such factor `E`, the divided-power property puts the
coefficient of degree `N` in `X E'/E` in `N` times `I`. Adding the contributions gives the same
congruence for the difference of the `N`th power sums.
-/

namespace MetaMathlibExt

open scoped Polynomial

@[expose] public section

/-- **Elementary symmetric functions of a polynomial.** Let $P$ be a polynomial of degree $d$ over
a commutative ring, with $d = 0$ for $P = 0$. For a natural number $n$, $e_n(P)$ is $(-1)^n$ times
the coefficient of $X^{d - n}$ in $P$ if $n \le d$, and $0$ if $n > d$. In particular
$e_0(P) = 1$ when $P$ is monic.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
noncomputable def polyElemSymm {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) : A :=
  if n ≤ P.natDegree then (-1) ^ n * P.coeff (P.natDegree - n) else 0

/-- **The zeroth elementary symmetric function of a monic polynomial.** For every monic
polynomial $P$ over a commutative ring, $e_0(P) = 1$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyElemSymm_zero {A : Type*} [CommRing A] {P : A[X]} (hP : P.Monic) :
    polyElemSymm P 0 = 1 := by
  simp [polyElemSymm, hP.coeff_natDegree]

/-- **Elementary symmetric functions vanish above the degree.** Let $P$ be a polynomial of degree
$d$ over a commutative ring, with $d = 0$ for $P = 0$. Then $e_n(P) = 0$ for every $n > d$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyElemSymm_of_natDegree_lt {A : Type*} [CommRing A] {P : A[X]} {n : ℕ}
    (h : P.natDegree < n) : polyElemSymm P n = 0 := by
  simp [polyElemSymm, Nat.not_le.mpr h]

/-- **Power sums of a polynomial.** For a polynomial $P$ over a commutative ring $A$, with
elementary symmetric functions $e_i = e_i(P)$, the power sums $p_n = p_n(P) \in A$ are defined
recursively: $p_0$ is the degree of $P$ as a natural number ($0$ for $P = 0$), and for
$n \ge 1$ Newton's identity holds:

$$p_n = \sum_{i=1}^{n-1} (-1)^{i-1} e_i\, p_{n-i} + (-1)^{n-1} n\, e_n.$$

If $P$ is monic and $P = (X - \alpha_1) \cdots (X - \alpha_d)$, then
$p_n = \alpha_1^n + \cdots + \alpha_d^n$ for every $n$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Sections 2.1 and 3.2 (Newton's identities,
Macdonald I.2.11'). -/
noncomputable def polyPowerSum {A : Type*} [CommRing A] (P : A[X]) : ℕ → A
  | 0 => P.natDegree
  | n + 1 => (-1) ^ n * ((n + 1 : ℕ) : A) * polyElemSymm P (n + 1) +
      ∑ i : Fin n, (-1) ^ (i : ℕ) * polyElemSymm P (i + 1) * polyPowerSum P (n - i)
  decreasing_by omega

/-- **The zeroth power sum of a polynomial is its degree.** For every polynomial $P$ over a
commutative ring $A$, the power sum $p_0(P)$ equals the degree of $P$ as a natural number
(taken to be $0$ for $P = 0$), viewed as an element of $A$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2, Notation. -/
theorem polyPowerSum_zero {A : Type*} [CommRing A] (P : A[X]) :
    polyPowerSum P 0 = P.natDegree := by
  rw [polyPowerSum]

/-- **The first power sum is the first elementary symmetric function.** For every polynomial $P$
over a commutative ring, $p_1(P) = e_1(P)$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2 (Newton's identities). -/
theorem polyPowerSum_one {A : Type*} [CommRing A] (P : A[X]) :
    polyPowerSum P 1 = polyElemSymm P 1 := by
  rw [polyPowerSum]
  simp

/-- **Newton's recurrence for the power sums of a polynomial.** For every polynomial $P$ over a
commutative ring and every $n \ge 0$, writing $e_i = e_i(P)$ and $p_i = p_i(P)$ for the
elementary symmetric functions and power sums of $P$,

$$p_{n+1} = (-1)^n (n+1)\, e_{n+1} + \sum_{i=0}^{n-1} (-1)^i e_{i+1}\, p_{n-i}.$$

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 3.2 (Newton's identities). -/
theorem polyPowerSum_succ {A : Type*} [CommRing A] (P : A[X]) (n : ℕ) :
    polyPowerSum P (n + 1) = (-1) ^ n * ((n + 1 : ℕ) : A) * polyElemSymm P (n + 1) +
      ∑ i : Fin n, (-1) ^ (i : ℕ) * polyElemSymm P (i + 1) * polyPowerSum P (n - i) := by
  rw [polyPowerSum]

end

open PowerSeries
open scoped PowerSeries

variable {A : Type*} [CommRing A]

private noncomputable def ghost (u : A⟦X⟧ˣ) : A⟦X⟧ :=
  X * derivative (u : A⟦X⟧) * (u⁻¹ : A⟦X⟧ˣ).val

private theorem ghost_mul (u v : A⟦X⟧ˣ) : ghost (u * v) = ghost u + ghost v := by
  simp only [ghost, Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  ring_nf
  simp [mul_assoc, mul_left_comm, mul_comm]

private noncomputable def euler (k : ℕ) (hk : k ≠ 0) (a : A) : A⟦X⟧ˣ :=
  Units.mkOfMulEqOne (1 - C a * X ^ k) (expand k hk (mk (a ^ ·))) (by
    have h := congrArg (expand k hk) (congrArg (rescale a) (mk_one_mul_one_sub_eq_one A))
    simpa [rescale_mk, rescale_X, expand_C, mul_comm] using h)

private theorem ghost_euler (k : ℕ) (hk : k ≠ 0) (a : A) :
    ghost (euler k hk a) = (k : A⟦X⟧) * (1 - ((euler k hk a)⁻¹).val) := by
  have he : X * derivative (↑(euler k hk a) : A⟦X⟧) =
      (k : A⟦X⟧) * ((euler k hk a).val - 1) := by
    change X * derivative (1 - C a * X ^ k) = _ * ((1 - C a * X ^ k) - 1)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [map_sub, derivative_one, derivative_C_mul_X_pow, Nat.succ_sub_one, pow_succ]
    simp only [map_mul, Nat.cast_succ, map_add, map_one, map_natCast]
    ring
  rw [ghost, he, mul_assoc, sub_mul, Units.mul_inv, one_mul]

private theorem coeff_ghost_euler {I : Ideal A} (hI : IsDividedPowerIdeal I)
    (k : ℕ) (hk : k ≠ 0) {a : A} (ha : a ∈ I) (N : ℕ) (hN : N ≠ 0) :
    ∃ c ∈ I, coeff N (ghost (euler k hk a)) = (N : A) * c := by
  rw [ghost_euler, coeff_natCast_mul, map_sub, coeff_one, ite_eq_right hN, zero_sub]
  change ∃ c ∈ I, (k : A) * -(coeff N (expand k hk (mk (a ^ ·)))) = (N : A) * c
  rw [coeff_expand]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := fun h ↦ hN (by simp [h])
    obtain ⟨c, hc, he⟩ := hI.exists_pow_sub_pow_eq_mul (y := 0) (by simpa using ha) m
    simp only [zero_pow hm, sub_zero] at he
    refine ⟨-c, I.neg_mem hc, ?_⟩
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk), coeff_mk, he, Nat.cast_mul]
    ring
  · exact ⟨0, I.zero_mem, by simp⟩

private theorem coeff_euler_mul (u : A⟦X⟧ˣ) (k : ℕ) (hk : k ≠ 0) (a : A) (j : ℕ) :
    coeff j ((euler k hk a * u).val) = coeff j u.val -
      a * (if k ≤ j then coeff (j - k) u.val else 0) := by
  change coeff j ((1 - C a * X ^ k) * u.val) = _
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul']

private theorem coeff_eulerDerivative (f : A⟦X⟧) (j : ℕ) :
    coeff j (X * derivative f) = (j : A) * coeff j f := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem ghost_vanish (u : A⟦X⟧ˣ) (N : ℕ)
    (hu : ∀ j, 0 < j → j ≤ N → coeff j u.val = 0) : coeff N (ghost u) = 0 := by
  rw [ghost, coeff_mul]
  refine Finset.sum_eq_zero fun ⟨i,j⟩ hij ↦ ?_
  have := Finset.mem_antidiagonal.mp hij
  rw [coeff_eulerDerivative]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hu i (Nat.pos_of_ne_zero hi) (by omega)]

-- Multiplying by 1 - a X^(k+1) kills the first remaining coefficient.
private theorem ghost_deep {I : Ideal A} (hI : IsDividedPowerIdeal I) (N : ℕ) (hN : N ≠ 0)
    (k : ℕ) (u : A⟦X⟧ˣ) (h0 : coeff 0 u.val = 1)
    (hmem : ∀ j, 0 < j → j ≤ N → coeff j u.val ∈ I)
    (hz : ∀ j, 0 < j → j ≤ k → coeff j u.val = 0) :
    ∃ c ∈ I, coeff N (ghost u) = (N : A) * c := by
  by_cases hk : k < N
  · let a := coeff (k + 1) u.val
    let e := euler (k + 1) k.succ_ne_zero a
    have ha := hmem (k + 1) k.succ_pos hk
    have step := coeff_euler_mul u (k + 1) k.succ_ne_zero a
    have v0 : coeff 0 (e * u).val = 1 := by
      rw [step]
      simpa using h0
    have vm (j : ℕ) (hj : 0 < j) (hjN : j ≤ N) : coeff j (e * u).val ∈ I := by
      rw [step]
      exact I.sub_mem (hmem j hj hjN) (I.mul_mem_right _ ha)
    have vz (j : ℕ) (hj : 0 < j) (hjk : j ≤ k + 1) : coeff j (e * u).val = 0 := by
      rw [step]
      rcases eq_or_lt_of_le hjk with rfl | hjk
      · simp [h0, a]
      · simp [Nat.not_le.mpr hjk, hz j hj (by omega)]
    obtain ⟨b, hb, heq⟩ := ghost_deep hI N hN (k + 1) (e * u) v0 vm vz
    obtain ⟨d, hd, hed⟩ := coeff_ghost_euler (a := a) hI (k + 1) k.succ_ne_zero ha N hN
    rw [ghost_mul, map_add] at heq
    refine ⟨b - d, I.sub_mem hb hd, ?_⟩
    linear_combination heq - hed
  · exact ⟨0, I.zero_mem, by simpa using ghost_vanish u N (fun j hj h ↦ hz j hj (by omega))⟩
termination_by N - k

private noncomputable def coeffUnit (P : A[X]) (hP : P.Monic) : A⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff
    (mk fun n ↦ (-1 : A) ^ n * polyElemSymm P n)) by simp [polyElemSymm_zero hP])).unit

private theorem coeff_coeffUnit {P : A[X]} (hP : P.Monic) (n : ℕ) :
    coeff n (coeffUnit P hP).val = (-1 : A) ^ n * polyElemSymm P n := by
  simp [coeffUnit, IsUnit.unit_spec]

private theorem newton_derivative {P : A[X]} (hP : P.Monic) :
    (coeffUnit P hP).val * mk (fun n ↦ polyPowerSum P (n + 1)) =
      -derivative (coeffUnit P hP).val := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    map_neg, coeff_derivative]
  simp only [coeff_coeffUnit, coeff_mk, pow_zero, polyElemSymm_zero hP, one_mul, Nat.sub_zero]
  rw [polyPowerSum_succ P n, ← Fin.sum_univ_eq_sum_range, pow_succ]
  have cancel : (∑ i : Fin n, (-1 : A) ^ (i.val + 1) * polyElemSymm P (i.val + 1) *
      polyPowerSum P (n - (i.val + 1) + 1)) =
      -∑ i : Fin n, (-1 : A) ^ i.val * polyElemSymm P (i.val + 1) * polyPowerSum P (n - i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n - (i.val + 1) + 1 = n - i.val by have := i.isLt; omega, pow_succ]
    ring
  rw [cancel, Nat.cast_succ]
  ring

private theorem coeff_ghost_poly {P : A[X]} (hP : P.Monic) (n : ℕ) :
    coeff (n + 1) (ghost (coeffUnit P hP)) = -polyPowerSum P (n + 1) := by
  have eqn : derivative (coeffUnit P hP).val =
      -((coeffUnit P hP).val * mk (fun n ↦ polyPowerSum P (n + 1))) := by
    rw [newton_derivative hP, neg_neg]
  rw [ghost, eqn, mul_neg, neg_mul, map_neg]
  congr 1
  rw [mul_assoc X, mul_right_comm (coeffUnit P hP).val, Units.mul_inv, one_mul,
    coeff_succ_X_mul, coeff_mk]

private theorem quotient_coeff_mem {I : Ideal A} {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ} (h : ∀ j, 1 ≤ j → j ≤ N → polyElemSymm P j - polyElemSymm Q j ∈ I)
    (j : ℕ) (hj : 0 < j) (hjN : j ≤ N) :
    coeff j ((coeffUnit Q hQ * (coeffUnit P hP)⁻¹).val) ∈ I := by
  let u := coeffUnit P hP
  let v := coeffUnit Q hQ
  have eqn : (v * u⁻¹).val = (v.val - u.val) * (u⁻¹).val + 1 := by
    rw [sub_mul, Units.mul_inv, sub_add_cancel, Units.val_mul]
  rw [eqn, map_add, coeff_one, ite_eq_right hj.ne', add_zero, coeff_mul]
  refine I.sum_mem fun ⟨a,b⟩ hab ↦ I.mul_mem_right _ ?_
  rw [map_sub, coeff_coeffUnit, coeff_coeffUnit, ← mul_sub]
  by_cases ha : a = 0
  · simp [ha, polyElemSymm_zero hQ, polyElemSymm_zero hP]
  · have hab' := Finset.mem_antidiagonal.mp hab
    have hh := I.neg_mem (h a (Nat.pos_of_ne_zero ha) (by omega))
    exact I.mul_mem_left _ (by simpa only [neg_sub] using hh)

-- The Euler-factor argument needs neither localization nor torsion-freeness.
set_option linter.unusedVariables false in
/-- **Congruent elementary symmetric functions give deep power-sum congruences.** Let $p$ be a
prime and let $A$ be a commutative ring without additive torsion in which every natural number
not divisible by $p$ is a unit (a torsion-free $\mathbb{Z}_{(p)}$-algebra). Let
$\mathfrak{a}$ be a divided-power ideal of $A$, let $P, Q \in A[X]$ be monic and let $N \ge 1$;
write $e_n$ and $p_n$ for the elementary symmetric functions and power sums of a polynomial.
If $e_n(P) - e_n(Q) \in \mathfrak{a}$ for every $n$ with $1 \le n \le N$, then there is
$c \in \mathfrak{a}$ with $p_N(P) - p_N(Q) = N c$, that is,
$p_N(P) \equiv p_N(Q) \pmod{N \mathfrak{a}}$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 12 (`integers-2024-A46-prop-12`). -/
public theorem polyPowerSum_sub_mem_of_polyElemSymm_sub_mem {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [IsAddTorsionFree A] (hA : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : A))
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I) :
    ∃ c ∈ I, polyPowerSum P N - polyPowerSum Q N = (N : A) * c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  let u := coeffUnit P hP
  let v := coeffUnit Q hQ
  have hu : constantCoeff u.val = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffUnit, polyElemSymm_zero hP]; simp
  have hv : constantCoeff v.val = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffUnit, polyElemSymm_zero hQ]; simp
  have hi : constantCoeff (u⁻¹).val = 1 := by
    have hh := congrArg (constantCoeff (R := A)) u.val_inv
    rw [map_mul, hu, one_mul, map_one] at hh
    exact hh
  obtain ⟨c, hc, he⟩ := ghost_deep hI _ n.succ_ne_zero 0 (v * u⁻¹)
    (by simp [coeff_zero_eq_constantCoeff_apply, hv, hi]) (quotient_coeff_mem hP hQ h)
    (by omega)
  refine ⟨c, hc, ?_⟩
  have heq := congrArg (coeff (n + 1) (R := A)) (ghost_mul (v * u⁻¹) u)
  rw [inv_mul_cancel_right, map_add, he] at heq
  rw [coeff_ghost_poly, coeff_ghost_poly] at heq
  linear_combination heq

end MetaMathlibExt
