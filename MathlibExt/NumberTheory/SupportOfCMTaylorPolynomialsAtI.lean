/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Defs
import Mathlib

/-! # Integer polynomials for the normalized Taylor coefficients of the weight-four series -/

namespace MetaMathlibExt
open Polynomial
private noncomputable def step (m : ℕ) (p q : ℤ[X]) :=
  6 * ((X ^ 2 - 1) * q.derivative) - C (2 * (m + 2) : ℤ) * (X * q) - C ((m : ℤ) * (m + 3)) * p

private noncomputable def pair : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, C (-4) * X)
  | n + 1 => ((pair n).2, step (n + 1) (pair n).1 (pair n).2)

private noncomputable abbrev P (i : ℕ) :=
  (pair i).1

private theorem recur (n : ℕ) : P (n + 2) = step (n + 1) (P n) (P (n + 1)) :=
  rfl

private def ck (m j : ℕ) (p q : ℕ → ℤ) :=
  (if j = 0 then 0 else (6 * (j - 1 : ℕ) - 2 * ((m : ℤ) + 2)) * q (j - 1)) -
      6 * (j + 1 : ℕ) * q (j + 1) -
    m * ((m : ℤ) + 3) * p j

private theorem coeffStep (m j : ℕ) (p q : ℤ[X]) :
    (step m p q).coeff j = ck m j p.coeff q.coeff := by
  unfold step ck; rw [sub_mul, one_mul];
  simp only [coeff_sub, coeff_ofNat_mul, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
  rcases j with _ | j
  · simp
  · rw [coeff_X_mul]; rcases j with _ | k
    · norm_num; ring
    · simp only [Nat.add_one_sub_one, Nat.reduceLeDiff, ite_true, Nat.add_one_ne_zero,
        ite_false, Nat.reduceSubDiff];
      push_cast; ring

private def cp : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (fun j ↦ if j = 0 then 1 else 0, fun j ↦ if j = 1 then -4 else 0)
  | n + 1 => ((cp n).2, fun j ↦ ck (n + 1) j (cp n).1 (cp n).2)

private abbrev coeff (n j : ℕ) :=
  (cp n).1 j

private theorem represent (n : ℕ) : coeff n = (P n).coeff := by
  induction n using Nat.twoStepInduction with
  | zero => funext j; simp [coeff, cp, P, pair, coeff_one]
  | one => funext j; by_cases e : j = 1 <;> simp [coeff, cp, P, pair, coeff_X, e, eq_comm]
  | more n h0 h1 => funext j; rw [recur, coeffStep, ← h0, ← h1]; rfl

private theorem support (n j : ℕ) (h : coeff n j ≠ 0) : j % 2 = n % 2 ∧ 3 * j ≤ n + 2 := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero =>
    by_cases e : j = 0; · subst j; decide
    exact False.elim (h (by simp [coeff, cp, e]))
  | one =>
    by_cases e : j = 1; · subst j; decide
    exact False.elim (h (by simp [coeff, cp, e]))
  | more n h0 h1 =>
    by_contra bad
    have prev : coeff n j = 0 := by by_contra nz; obtain ⟨_, _⟩ := h0 j nz; omega
    have upper : coeff (n + 1) (j + 1) = 0 := by
      by_contra nz; obtain ⟨_, _⟩ := h1 (j + 1) nz
      omega
    change ck (n + 1) j (coeff n) (coeff (n + 1)) ≠ 0 at h
    by_cases zero : j = 0
    · exact h (by simp [ck, zero, zero ▸ upper, zero ▸ prev])
    · by_cases nz : coeff (n + 1) (j - 1) = 0
      · exact h (by simp [ck, zero, prev, upper, nz])
      · obtain ⟨par, deg⟩ := h1 (j - 1) nz
        have edge : 3 * (j - 1) = n + 3 := by omega
        have cancel : 6 * ((j - 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) + 2 : ℤ) = 0 := by omega
        push_cast at cancel; exact h (by simp [ck, zero, prev, upper, cancel])

private theorem five (n j : ℕ) : 5 ∣ coeff (n + 2) j := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero =>
    by_cases h : j < 2
    · interval_cases j <;> decide +kernel
    · have z : coeff 2 j = 0 := by by_contra e; have := (support 2 j e).2; omega
      simp [z]
  | one =>
    by_cases h : j < 2
    · interval_cases j <;> decide +kernel
    · have z : coeff 3 j = 0 := by by_contra e; have := (support 3 j e).2; omega
      simp [z]
  | more n h0 h1 =>
    change 5 ∣ ck (n + 3) j (coeff (n + 2)) (coeff (n + 3))
    unfold ck; apply dvd_sub
    · apply dvd_sub
      · split_ifs; · exact dvd_zero _
        exact dvd_mul_of_dvd_right (h1 (j - 1)) _
      · exact dvd_mul_of_dvd_right (h1 (j + 1)) _
    · exact dvd_mul_of_dvd_right (h0 j) _

private noncomputable def normPair : ℕ → ℚ[X] × ℚ[X]
  | 0 => (1, C (-1 / 3) * X)
  | n + 1 =>
    let (p, q) := normPair n
    (q,
      C (1 / 2) * ((X ^ 2 - 1) * q.derivative) - C (((n + 1 : ℕ) + 2 : ℚ) / 6) * (X * q) -
        C (((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) + 3) / 144) * p)

private theorem scaled (n : ℕ) :
    (P n).map (Int.castRingHom ℚ) = C ((12 : ℚ) ^ n) * (normPair n).1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P, pair, normPair]
  | one =>
    change (C (-4) * X).map (Int.castRingHom ℚ) = C (12 ^ 1) * (C (-1 / 3) * X)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← mul_assoc, ← C_mul];
    norm_num
  | more n h0 h1 =>
    let a : ℚ := ((n + 1 : ℕ) : ℚ)
    let c := C (R := ℚ)
    have der := congrArg Polynomial.derivative h1
    rw [derivative_map, derivative_C_mul] at der
    rw [recur];
    simp only [step, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, h0, h1,
      der]
    have n₁ : (Int.castRingHom ℚ) (2 * ((n + 1 : ℕ) + 2 : ℤ)) = 2 * (a + 2) := by simp [a]
    have n₂ : (Int.castRingHom ℚ) (((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) + 3 : ℤ)) = a * (a + 3) :=
      by simp [a]
    rw [n₁, n₂]
    change
      6 * ((X ^ 2 - 1) * (c (12 ^ (n + 1)) * ((normPair n).2).derivative)) -
            c (2 * (a + 2)) * (X * (c (12 ^ (n + 1)) * (normPair n).2)) -
          c (a * (a + 3)) * (c (12 ^ n) * (normPair n).1) =
        c (12 ^ (n + 2)) *
          (c (1 / 2) * ((X ^ 2 - 1) * ((normPair n).2).derivative) -
              c ((a + 2) / 6) * (X * (normPair n).2) -
            c (a * (a + 3) / 144) * (normPair n).1)
    have e1 : c (12 ^ (n + 2)) * c (1 / 2) = 6 * c (12 ^ (n + 1)) := by
      change C _ * C _ = C (6 : ℚ) * C _; rw [← C_mul, ← C_mul]; congr 1; ring
    have e2 : c (12 ^ (n + 2)) * c ((a + 2) / 6) = c (2 * (a + 2)) * c (12 ^ (n + 1)) := by
      rw [← map_mul, ← map_mul]; congr 1; ring
    have e3 : c (12 ^ (n + 2)) * c (a * (a + 3) / 144) = c (a * (a + 3)) * c (12 ^ n) := by
      rw [← map_mul, ← map_mul]; congr 1; ring
    linear_combination
      -((X ^ 2 - 1) * ((normPair n).2).derivative) * e1 + (X * (normPair n).2) * e2 +
        (normPair n).1 * e3

private theorem polynomialData :
    P 2 = C 20 ∧
      P 4 = C 360 + C 480 * X ^ 2 ∧
        P 6 = C 25920 + C 34560 * X ^ 2 ∧ P 8 = C 984960 + C 5667840 * X ^ 2 := by
  have eqAt (n : ℕ) (Q : ℤ[X]) (hQ : Q.natDegree ≤ 3) (hn : n ≤ 8)
    (lo : ∀ j : Fin 4, coeff n j = Q.coeff j) : P n = Q := by
    ext j; rw [← represent]; by_cases hj : j < 4
    · exact lo ⟨j, hj⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]; by_contra nz;
      have := (support n j nz).2; omega
  have gen {n : ℕ} {a b : ℤ} (hn : n ≤ 8)
    (h : ∀ j : Fin 4, coeff n j = (if j.val = 0 then a else if j.val = 2 then b else 0)) :
    P n = C a + C b * X ^ 2 := by
    apply eqAt n _ (by compute_degree; decide) hn; intro j
    rw [h];
    fin_cases j <;> simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow] <;> norm_num
  have e2 := gen (n := 2) (a := 20) (b := 0) (by decide) (by decide +kernel)
  exact
    ⟨by simpa using e2, gen (by decide) (by decide +kernel),
      gen (by decide) (by decide +kernel), gen (by decide) (by decide +kernel)⟩

private theorem constant (n : ℕ) : (normPair n).1.coeff 0 = (coeff n 0 : ℚ) / 12 ^ n := by
  have h := congrArg (fun p : ℚ[X] ↦ p.coeff 0) (scaled n)
  simp only [coeff_map, coeff_C_mul, Int.coe_castRingHom, ← represent] at h
  apply (eq_div_iff (pow_ne_zero _ (by norm_num))).mpr; rw [mul_comm]; exact h.symm

/-- **Support and five-divisibility in the normalized CM Taylor polynomials at i**

Start with $P_0=1$, $P_1=-4t$. The integral recurrence is
$P_{n+1}=6(t^2-1)P'_n-2(n+2)tP_n-n(n+3)P_{n-1}$. Then $P_n=12^np_n$, where $p_n$
is Zagier’s rational polynomial for the weight-four Taylor expansion at $i$. A term
$t^j$ can occur only for $j\equiv n\pmod2$ and $3j\le n+2$. Every coefficient of
$P_n$ is divisible by five for $n\ge2$. For example $P_4=360+480t^2$ and
$P_8=984960+5667840t^2$. The constants $p_n(0)$ at $n=10,12,14,16$ are
$155/55296,2165/1327104,34405/11943936,80585/31850496$; every odd constant is zero.

Source: Don Zagier, [Elliptic Modular Forms and Their Applications](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf#page=88),
§6.3, Proposition 28, p. 88. The proposition supplies the CM interpretation; the support,
divisibility and rational constants here follow from its polynomial recurrence. -/
public theorem support_of_cm_taylor_polynomials_at_i :
    ∃ (P : ℕ → ℤ[X]) (p : ℕ → ℚ[X]),
      P 0 = 1 ∧
        P 1 = C (-4) * X ∧
          p 0 = 1 ∧
            p 1 = C (-1 / 3) * X ∧
              (∀ n : ℕ,
                  P (n + 2) =
                    6 * ((X ^ 2 - 1) * (P (n + 1)).derivative) -
                        C (2 * ((n + 1 : ℕ) + 2 : ℤ)) * (X * P (n + 1)) -
                      C (((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) + 3)) * P n) ∧
                (∀ n : ℕ,
                    p (n + 2) =
                      C (1 / 2) * ((X ^ 2 - 1) * (p (n + 1)).derivative) -
                          C (((n + 1 : ℕ) + 2 : ℚ) / 6) * (X * p (n + 1)) -
                        C (((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) + 3) / 144) * p n) ∧
                  (∀ n, (P n).map (Int.castRingHom ℚ) = C ((12 : ℚ) ^ n) * p n) ∧
                    (∀ n j, (P n).coeff j ≠ 0 → j % 2 = n % 2 ∧ 3 * j ≤ n + 2) ∧
                      (∀ n j, 5 ∣ (P (n + 2)).coeff j) ∧
                        P 2 = C 20 ∧
                          P 4 = C 360 + C 480 * X ^ 2 ∧
                            P 6 = C 25920 + C 34560 * X ^ 2 ∧
                              P 8 = C 984960 + C 5667840 * X ^ 2 ∧
                                (∀ n, (p (2 * n + 1)).eval 0 = 0) ∧
                                  ((p 10).eval 0, (p 12).eval 0, (p 14).eval 0,
                                      (p 16).eval 0) =
                                    (155 / 55296, 2165 / 1327104, 34405 / 11943936,
                                      80585 / 31850496) := by
  refine
    ⟨P, fun n ↦ (normPair n).1, rfl, rfl, rfl, rfl, recur, fun _ ↦ rfl, scaled, ?_, ?_,
      polynomialData.1, polynomialData.2.1, polynomialData.2.2.1, polynomialData.2.2.2, ?_,
      ?_⟩
  · intro n j; rw [← represent]; exact support n j
  · intro n j; rw [← represent]; exact five n j
  · intro n; rw [← coeff_zero_eq_eval_zero, constant];
    have e : coeff (2 * n + 1) 0 = 0 := by by_contra nz; have := (support _ _ nz).1; omega
    rw [e]; simp
  · simp only [← coeff_zero_eq_eval_zero, constant]; decide +kernel

end MetaMathlibExt
