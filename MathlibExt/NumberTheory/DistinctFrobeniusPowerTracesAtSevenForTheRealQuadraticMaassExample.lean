/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib

/-! # Power traces for a real quadratic character at seven -/

namespace MetaMathlibExt

open Real

private theorem impossible (m n : ℕ) (hn : 0 < n) :
    (3 + √2 : ℝ) ^ n ≠ (3 - √2) ^ n * (1 + √2) ^ m := by
  let sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
  let e : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨√2, by norm_num⟩
  let v : ℤ√2 →+* ZMod 7 := Zsqrtd.lift ⟨-3, by decide⟩
  let A : ℤ√2 := ⟨3, 1⟩; let B : ℤ√2 := ⟨3, -1⟩; let U : ℤ√2 := ⟨1, 1⟩
  intro h
  have eq : A ^ n = B ^ n * U ^ m := by
    apply
      Zsqrtd.lift_injective (R := ℝ) (d := 2) ⟨√2, by norm_num⟩
        (fun a ↦ by
          by_cases h : a ≤ -2; · nlinarith
          by_cases k : 2 ≤ a; · nlinarith
          interval_cases a <;> decide)
    change e (A ^ n) = e (B ^ n * U ^ m); simp only [map_pow, map_mul]
    simpa [e, A, B, U, Zsqrtd.lift_apply_apply, sub_eq_add_neg] using h
  have eq' := congrArg v eq
  simp only [map_pow, map_mul, show v A = 0 by decide, show v B = 6 by decide,
    show v U = 5 by decide, zero_pow hn.ne'] at eq'
  exact
    (mul_ne_zero (pow_ne_zero n (by decide : (6 : ZMod 7) ≠ 0))
        (pow_ne_zero m (by decide : (5 : ZMod 7) ≠ 0)))
      eq'.symm

private theorem logIrr : Irrational (log ((3 + √2) / (3 - √2)) / log (1 + √2)) := by
  have hs : 0 < √2 := by positivity
  have hB : 0 < 3 - √2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hU : 0 < log (1 + √2) := Real.log_pos (by linarith)
  have hR : 0 < log ((3 + √2) / (3 - √2)) := Real.log_pos ((one_lt_div hB).mpr (by linarith))
  rintro ⟨q, h⟩
  have hq : 0 ≤ q := by exact_mod_cast (show 0 ≤ (q : ℝ) by rw [h]; positivity)
  have num : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have h' : (q.num.toNat : ℝ) / (q.den : ℝ) = log ((3 + √2) / (3 - √2)) / log (1 + √2) := by
    rw [Rat.cast_def] at h; rw [← num, Int.cast_natCast] at h; exact h
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have v := (div_eq_div_iff hd hU.ne').mp h'
  have E : ((3 + √2) / (3 - √2)) ^ q.den = (1 + √2) ^ q.num.toNat := by
    apply Real.log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity)
    rw [Real.log_pow, Real.log_pow]; linarith
  rw [div_pow, div_eq_iff (pow_ne_zero _ hB.ne')] at E
  exact impossible q.num.toNat q.den (Nat.pos_of_ne_zero q.den_nz) (E.trans (mul_comm _ _))

private theorem cosInj (r : ℝ) (hr : Irrational r) :
    Function.Injective (fun n : ℕ ↦ 2 * Real.cos (n * π * r)) := by
  intro m n h; have h' : Real.cos (m * π * r) = Real.cos (n * π * r) := by linarith
  obtain ⟨k, eq | eq⟩ := Real.cos_eq_cos_iff.mp h'
  · by_contra ne
    have d : (n : ℤ) - m ≠ 0 := by omega
    apply (irrational_iff_ne_rational _).mp hr (2 * k) ((n : ℤ) - m) d
    rw [eq_div_iff (by exact_mod_cast d)]; push_cast
    apply mul_right_cancel₀ Real.pi_ne_zero; linarith only [eq]
  · by_contra ne
    have d : (n : ℤ) + m ≠ 0 := by omega
    apply (irrational_iff_ne_rational _).mp hr (2 * k) ((n : ℤ) + m) d
    rw [eq_div_iff (by exact_mod_cast d)]; push_cast
    apply mul_right_cancel₀ Real.pi_ne_zero; ring_nf at *; linarith

private noncomputable def charVal (x y : ℝ) : ℂ :=
  Complex.exp ((Real.pi / Real.log (1 + √2) * Real.log |x / y| : ℝ) * Complex.I)

private theorem mult (x y a b : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    charVal (x * a) (y * b) = charVal x y * charVal a b := by
  unfold charVal
  rw [mul_div_mul_comm, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (div_ne_zero hx hy)) (abs_ne_zero.mpr (div_ne_zero ha hb)),
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

open Classical in
/-- **Distinct power traces at seven for the real quadratic Maass character**

For $u=1+\sqrt2$ put $\chi(x,y)=\exp(i\pi\log|x/y|/\log u)$. The two arguments are
real embeddings of a nonzero generator. Multiplying it by a power of $u$ or by $-1$ does not
change the character. At $7=(3+\sqrt2)(3-\sqrt2)$ put $r=\log((3+\sqrt2)/(3-\sqrt2))/\log u$.
The Frobenius power traces are $2\cos(m\pi r)$ for $m\ge0$; they are pairwise distinct.
Indeed, any rational value of $r$ would contradict reduction at $\sqrt2=-3$ modulo seven.
These are traces of powers of one matrix, not Fourier coefficients at prime-power indices.

Source: Kevin Buzzard, [Explicit Maass forms](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/explicit_maass_forms.pdf#page=7),
§3.2, p. 7. The character and trace at seven are given there. Irrationality of the angle ratio
and infinitude of the power traces follow from the factorization of seven. -/
public theorem distinct_frobenius_power_traces_at_seven_for_the_real_quadratic_maass_example :
    let u := 1 + √2
    let χ (x y : ℝ) := Complex.exp ((π / log u * log |x / y| : ℝ) * Complex.I)
    let r := log ((3 + √2) / (3 - √2)) / log u
    let z := χ (3 + √2) (3 - √2)
    (∀ x y a b : ℝ, x ≠ 0 → y ≠ 0 → a ≠ 0 → b ≠ 0 → χ (x * a) (y * b) = χ x y * χ a b) ∧
      (∀ x y : ℝ,
          x ≠ 0 →
            y ≠ 0 → ∀ k : ℤ, χ (x * u ^ k) (y * (1 - √2) ^ k) = χ x y ∧ χ (-x) (-y) = χ x y) ∧
        Irrational r ∧
          (∀ m : ℕ, z ^ m + (z⁻¹) ^ m = (2 * Real.cos (m * π * r) : ℝ)) ∧
            Function.Injective (fun m : ℕ ↦ z ^ m + (z⁻¹) ^ m) ∧
              (Set.range (fun m : ℕ ↦ z ^ m + (z⁻¹) ^ m)).Infinite := by
  intro u χ r z
  have hs : 0 < √2 := by positivity
  have hu : 0 < log u := Real.log_pos (by dsimp [u]; linarith)
  have hB : 0 < 3 - √2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hv : 1 - √2 = -u⁻¹ := by
    apply (eq_neg_iff_add_eq_zero).mpr
    field_simp [show u ≠ 0 by dsimp [u]; positivity]; dsimp [u];
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have u0 : u ≠ 0 := by dsimp [u]; positivity
  have v0 : 1 - √2 ≠ 0 := by rw [hv]; exact neg_ne_zero.mpr (inv_ne_zero u0)
  have val (m : ℕ) : z ^ m + (z⁻¹) ^ m = (2 * Real.cos (m * π * r) : ℝ) := by
    have zz : z = Complex.exp ((π * r : ℝ) * Complex.I) := by
      dsimp only [z, χ, r]
      rw [abs_of_pos (div_pos (by positivity) hB)]; congr 3; ring
    rw [zz, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]; push_cast
    rw [Complex.cos]; ring_nf
  have inj : Function.Injective (fun m : ℕ ↦ z ^ m + (z⁻¹) ^ m) := by
    intro m n h
    exact cosInj r logIrr (Complex.ofReal_inj.mp ((val m).symm.trans (h.trans (val n))))
  refine ⟨mult, ?_, logIrr, val, inj, Set.infinite_range_of_injective inj⟩
  intro x y hx hy k; constructor
  · rw [show χ (x * u ^ k) (y * (1 - √2) ^ k) = χ x y * χ (u ^ k) ((1 - √2) ^ k) from
        mult _ _ _ _ hx hy (zpow_ne_zero _ u0) (zpow_ne_zero _ v0)]
    suffices χ (u ^ k) ((1 - √2) ^ k) = 1 by rw [this, mul_one]
    change Complex.exp _ = 1; apply Complex.exp_eq_one_iff.mpr; use k
    rw [Real.log_abs, Real.log_div (zpow_ne_zero _ u0) (zpow_ne_zero _ v0), Real.log_zpow,
      Real.log_zpow, hv, Real.log_neg_eq_log, Real.log_inv];
    push_cast; field_simp [hu.ne']; ring
  · dsimp only [χ]; rw [neg_div_neg_eq]

end MetaMathlibExt
