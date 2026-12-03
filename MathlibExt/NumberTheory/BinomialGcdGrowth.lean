/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Common divisors of binomial coefficients (Erdős Problem 698)

Erdős Problem 698: is there some `h(n) → ∞` such that for all `2 ≤ i < j ≤ n / 2`, `gcd(C(n, i),
C(n, j)) ≥ h(n)`?
-/


module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-!
# A uniform lower bound on common divisors of binomial coefficients

For `2 ≤ i < j ≤ n / 2`, the greatest common divisor `d` of `n.choose i` and `n.choose j`
satisfies `n ≤ d ^ 8`. A uniform lower bound tending to infinity is given by taking the
natural square root three times. The proof uses the positive cancellation among three
multinomial coefficients from George M. Bergman, *On common divisors of multinomial
coefficients*, Bull. Aust. Math. Soc. 83 (2011), 138–157, §2, equations (3)–(5).
It uses a weaker bound than the quantitative one in Bergman's Theorem 2.
-/

namespace MathlibExt.NumberTheory.BinomialGcdGrowthErdosProblem698Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #698, https://www.erdosproblems.com/698 (status PROVED
(LEAN)). UnsolvedMath record UM-30006983 (`EP-698`), dataset ulamai/UnsolvedMath v1.8.0.

`j ≤ n / 2` is `2 j ≤ n` (equivalent for integers); `h : ℕ → ℕ`. Compared with the
formal-conjectures statement `ErdosProblems/698.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 698: there is `h(n) → ∞` with `gcd(C(n, i), C(n, j)) ≥ h(n)` for all
`2 ≤ i < j ≤ n / 2`. -/
def binomialGcdLowerBoundTendsToInfinity : Prop :=
  ∃ h : ℕ → ℕ, Filter.Tendsto h Filter.atTop Filter.atTop ∧
    ∀ n i j : ℕ, 2 ≤ i → i < j → 2 * j ≤ n → h n ≤ Nat.gcd (n.choose i) (n.choose j)

end

private theorem choose_product_dvd (n j k h : ℕ) (hk : k ≤ j) :
    n.choose (k + h) ∣ n.choose j * j.choose k * (n - j).choose h := by
  have left := Nat.choose_mul (n := n) (k := j + h) (s := j) (by omega)
  rw [show j + h - j = h by omega] at left
  have inner := Nat.choose_mul (n := j + h) (k := j) (s := k) hk
  have other := Nat.choose_mul (n := j + h) (k := k + h) (s := k) (by omega)
  rw [show k + h - k = h by omega] at other
  have outer := Nat.choose_mul (n := n) (k := j + h) (s := k + h) (by omega)
  rw [show j + h - (k + h) = j - k by omega] at outer
  have symm : (j + h - k).choose (j - k) = (j + h - k).choose h := by
    rw [show j - k = j + h - k - h by omega, Nat.choose_symm (by omega)]
  refine ⟨(n - (k + h)).choose (j - k) * (k + h).choose k, ?_⟩
  calc
    n.choose j * j.choose k * (n - j).choose h =
        (n.choose j * (n - j).choose h) * j.choose k := by ac_rfl
    _ = n.choose (j + h) * ((j + h).choose j * j.choose k) := by rw [← left, Nat.mul_assoc]
    _ = (n.choose (j + h) * (j + h).choose (k + h)) * (k + h).choose k := by
      rw [inner, symm, ← other, Nat.mul_assoc]
    _ = _ := by rw [outer, Nat.mul_assoc]

-- Pascal's identity compares the terms using one of the newly added elements.
private theorem mul_choose_le_choose_add (a b k : ℕ) :
    b * a.choose k ≤ (a + b).choose (k + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Nat.add_succ, Nat.choose_succ_succ]
    simpa only [Nat.add_comm] using
      Nat.add_le_add ih (Nat.choose_le_choose k (Nat.le_add_right a b))

private theorem binomial_gcd_bound (n j k : ℕ) (hkj : k + 2 ≤ j) (hjn : 2 * j ≤ n) :
    n ≤ (Nat.gcd (n.choose (k + 2)) (n.choose j)) ^ 8 := by
  let u := n - j
  let r := n - (k + 1)
  let s := n - k
  let v := j - (k + 1)
  let a := j.choose (k + 2)
  let b := j.choose (k + 1)
  let c := j.choose k
  let B := n.choose (k + 1)
  let C := n.choose k
  let U := n.choose (k + 2)
  let V := n.choose j
  let d := Nat.gcd U V
  let ell := Nat.lcm U V
  let e := b * c * u * r
  have hn : 0 < n := by omega
  have hu : 0 < u := by dsimp [u]; omega
  have hr : 0 < r := by dsimp [r]; omega
  have ha : 0 < a := Nat.choose_pos hkj
  have hb : 0 < b := Nat.choose_pos (by omega)
  have hc : 0 < c := Nat.choose_pos (by omega)
  have hU : 0 < U := Nat.choose_pos (by omega)
  have hV : 0 < V := Nat.choose_pos (by omega)
  have he : 0 < e := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc) hu) hr
  have hdell : d * ell = U * V := Nat.gcd_mul_lcm U V
  have h0 : ell ∣ V * a := by
    apply Nat.lcm_dvd _ (Nat.dvd_mul_right _ _)
    simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.mul_one] using
      choose_product_dvd n j (k + 2) 0 hkj
  have h1 : ell ∣ V * b * u := by
    apply Nat.lcm_dvd _ ((Nat.dvd_mul_right V b).trans (Nat.dvd_mul_right _ _))
    simpa only [Nat.choose_one_right] using choose_product_dvd n j (k + 1) 1 (by omega)
  have h2 : ell ∣ V * c * u.choose 2 := by
    apply Nat.lcm_dvd _ ((Nat.dvd_mul_right V c).trans (Nat.dvd_mul_right _ _))
    exact choose_product_dvd n j k 2 (by omega)
  have hA : a * (k + 2) = b * v := Nat.choose_succ_right_eq j (k + 1)
  have hB : b * (k + 1) = c * (j - k) := Nat.choose_succ_right_eq j k
  have hC : u.choose 2 * 2 = u * (u - 1) := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq u 1
  have hd₀ : U ≤ d * a := by
    apply Nat.le_of_mul_le_mul_right _ hV
    calc
      U * V = d * ell := hdell.symm
      _ ≤ d * (V * a) := Nat.mul_le_mul_left d (Nat.le_of_dvd (Nat.mul_pos hV ha) h0)
      _ = d * a * V := by ac_rfl
  have hid : k + 2 ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      (k + 2) * a = b * v := by rw [Nat.mul_comm, hA]
      _ ≤ j * b := by
        rw [Nat.mul_comm j b]; exact Nat.mul_le_mul_left b (Nat.sub_le j (k + 1))
      _ ≤ (j + j).choose (k + 2) := mul_choose_le_choose_add j j (k + 1)
      _ ≤ U := Nat.choose_le_choose (k + 2) (by omega)
      _ ≤ d * a := hd₀
  -- The two quadratic terms in Bergman's difference cancel without division.
  have hdiff : (j - k) * u = v * (u - 1) + r := by
    have hjk : j - k = v + 1 := by dsimp [v]; omega
    have hran : r = u + v := by dsimp [r, u, v]; omega
    have hu' : u - 1 + 1 = u := by omega
    rw [hjk, hran]
    calc
      (v + 1) * u = v * u + u := by ring
      _ = v * (u - 1 + 1) + u := by rw [hu']
      _ = v * (u - 1) + (u + v) := by ring
  have hcancel : (k + 1) * (V * b * u) ^ 2 =
      (2 * (k + 2)) * (V * a) * (V * c * u.choose 2) + V ^ 2 * e := by
    calc
      _ = V ^ 2 * ((b * (k + 1)) * b * u * u) := by ring
      _ = V ^ 2 * (b * c * u * ((j - k) * u)) := by rw [hB]; ring
      _ = V ^ 2 * ((b * v) * c * (u * (u - 1))) + V ^ 2 * e := by
        rw [hdiff]; dsimp [e]; ring
      _ = _ := by rw [← hA, ← hC]; ring
  have hl : ell ^ 2 ≤ V ^ 2 * e := by
    have hleft : ell ^ 2 ∣ (k + 1) * (V * b * u) ^ 2 := by
      rw [pow_two, pow_two]; exact Nat.dvd_mul_left_of_dvd (mul_dvd_mul h1 h1) _
    have hright : ell ^ 2 ∣ (2 * (k + 2)) * (V * a) * (V * c * u.choose 2) := by
      rw [pow_two, Nat.mul_assoc]; exact Nat.dvd_mul_left_of_dvd (mul_dvd_mul h0 h2) _
    rw [hcancel] at hleft
    exact Nat.le_of_dvd (Nat.mul_pos (pow_pos hV 2) he) ((Nat.dvd_add_iff_right hright).mpr hleft)
  have hSquare : U ^ 2 ≤ d ^ 2 * e := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hV 2)
    calc
      U ^ 2 * V ^ 2 = (U * V) ^ 2 := (mul_pow U V 2).symm
      _ = d ^ 2 * ell ^ 2 := by rw [← hdell, mul_pow]
      _ ≤ d ^ 2 * (V ^ 2 * e) := Nat.mul_le_mul_left _ hl
      _ = d ^ 2 * e * V ^ 2 := by ac_rfl
  have hBn : U * (k + 2) = B * r := Nat.choose_succ_right_eq n (k + 1)
  have hCn : B * (k + 1) = C * s := Nat.choose_succ_right_eq n k
  have hProd : e * (r * s) ≤ U ^ 2 * (k + 2) ^ 2 * (k + 1) * u := by
    calc
      e * (r * s) = (b * c) * (u * r * (r * s)) := by dsimp [e]; ring
      _ ≤ (B * C) * (u * r * (r * s)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_choose _ (by omega))
          (Nat.choose_le_choose _ (by omega)))
      _ = (B * r) * (C * s) * r * u := by ring
      _ = (B * r) ^ 2 * (k + 1) * u := by rw [← hCn]; ring
      _ = _ := by rw [← hBn]; ring
  have hBound : e * n ≤ 4 * U ^ 2 * (k + 2) ^ 2 * (k + 1) := by
    have hnr : n ≤ 2 * r := by dsimp [r]; omega
    have hns : n ≤ 2 * s := by dsimp [s]; omega
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      (e * n) * n = e * (n * n) := by ac_rfl
      _ ≤ e * ((2 * r) * (2 * s)) := Nat.mul_le_mul_left e (Nat.mul_le_mul hnr hns)
      _ = 4 * (e * (r * s)) := by ring
      _ ≤ 4 * (U ^ 2 * (k + 2) ^ 2 * (k + 1) * u) := Nat.mul_le_mul_left _ hProd
      _ = (4 * U ^ 2 * (k + 2) ^ 2 * (k + 1)) * u := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le n j)
  have h5 : n ≤ 4 * d ^ 5 := by
    have hsmall : (k + 2) ^ 2 * (k + 1) ≤ d ^ 2 * d := by
      simp only [pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul hid hid) (by omega)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hU 2)
    calc
      U ^ 2 * n ≤ (d ^ 2 * e) * n := Nat.mul_le_mul_right n hSquare
      _ = d ^ 2 * (e * n) := by ac_rfl
      _ ≤ d ^ 2 * (4 * U ^ 2 * (k + 2) ^ 2 * (k + 1)) := Nat.mul_le_mul_left _ hBound
      _ = (U ^ 2 * (4 * d ^ 2)) * ((k + 2) ^ 2 * (k + 1)) := by ac_rfl
      _ ≤ (U ^ 2 * (4 * d ^ 2)) * (d ^ 2 * d) := Nat.mul_le_mul_left _ hsmall
      _ = U ^ 2 * (4 * d ^ 5) := by ring
  have hd2 : 2 ≤ d := by omega
  have h43 : 4 ≤ d ^ 3 := calc
    4 ≤ 2 * 2 * d := by omega
    _ ≤ (d * d) * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul hd2 hd2)
    _ = _ := by ring
  calc
    n ≤ 4 * d ^ 5 := h5
    _ ≤ d ^ 3 * d ^ 5 := Nat.mul_le_mul_right _ h43
    _ = _ := by ring

private def lowerBound (n : ℕ) : ℕ := n.sqrt.sqrt.sqrt

private theorem tendsto_lowerBound : Filter.Tendsto lowerBound Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  refine ⟨k ^ 8, fun n hn => ?_⟩
  change k ≤ n.sqrt.sqrt.sqrt
  apply Nat.le_sqrt'.2
  apply Nat.le_sqrt'.2
  apply Nat.le_sqrt'.2
  convert hn using 1; ring

private theorem lowerBound_le_gcd (n i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (hjn : 2 * j ≤ n) :
    lowerBound n ≤ Nat.gcd (n.choose i) (n.choose j) := by
  let d := Nat.gcd (n.choose i) (n.choose j)
  have h : n ≤ d ^ 8 := by
    have h2 : i - 2 + 2 = i := by omega
    simpa only [h2] using binomial_gcd_bound n j (i - 2) (by omega) hjn
  change n.sqrt.sqrt.sqrt ≤ d
  have h' : n ≤ (((d ^ 2) ^ 2) ^ 2) := by convert h using 1; ring
  simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h'))

/--
Resolved true: Bergman proved `gcd(C(n, i), C(n, j)) ≫ n^{1/2} 2^i / i^{3/2}` for all `2 ≤ i < j ≤ n
/ 2` with an absolute implied constant, a lower bound tending to infinity with `n`;
erdosproblems.com/698 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#698, https://www.erdosproblems.com/698 (status PROVED (LEAN)); resolution: G. M. Bergman, On common
divisors of multinomial coefficients, Bull. Aust. Math. Soc. 83 (2011), 138-157, §2 (abstract: a
lower bound on the common divisor tending to infinity, as Erdős and Szekeres suggested);
erdosproblems.com/698: gcd(C(n, i), C(n, j)) ≫ n^{1/2} 2^i / i^{3/2} for all 2 ≤ i < j ≤ n/2, with
an absolute implied constant, https://doi.org/10.1017/S0004972710001723.
-/
public theorem binomialGcdLowerBoundTendsToInfinity_holds :
    binomialGcdLowerBoundTendsToInfinity := by
  exact ⟨lowerBound, tendsto_lowerBound, fun n i j hi hij hjn => lowerBound_le_gcd n i j hi hij hjn⟩

end MathlibExt.NumberTheory.BinomialGcdGrowthErdosProblem698Wanted
