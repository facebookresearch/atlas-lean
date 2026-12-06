/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal distances of roots of unity from one

A lower bound on a unit-circle chord controls the sum by a harmonic sum. Reducing by the
common divisor of the multiplier and the modulus accounts for the multiplicities.

## References

* O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular Inverse*,
  INTEGERS 24 (2024), Article A33, p. 7, Lemma 6 (residue multiplicities and the harmonic bound).
-/

namespace MetaMathlibExt

open Complex Finset

private noncomputable def reciprocalChord (x : ℝ) : ℝ :=
  (2 * |Real.sin (Real.pi * x)|)⁻¹

private theorem reciprocalChord_zero : reciprocalChord 0 = 0 := by
  simp [reciprocalChord]

private theorem reciprocalChord_add_nat (x : ℝ) (n : ℕ) :
    reciprocalChord (x + n) = reciprocalChord x := by
  unfold reciprocalChord
  rw [mul_add, mul_comm Real.pi (n : ℝ), Real.sin_add_nat_mul_pi, abs_mul, abs_pow]
  simp

private theorem reciprocalChord_nat_mod {r : ℕ} (hr : 0 < r) (a : ℕ) :
    reciprocalChord ((a : ℝ) / r) = reciprocalChord ((a % r : ℕ) / (r : ℝ)) := by
  have ha : (a : ℝ) = (a % r : ℕ) + (r : ℝ) * (a / r : ℕ) := by
    exact_mod_cast (Nat.mod_add_div a r).symm
  have hr' : (r : ℝ) ≠ 0 := by positivity
  calc
    reciprocalChord ((a : ℝ) / r) =
        reciprocalChord ((a % r : ℕ) / (r : ℝ) + (a / r : ℕ)) := by
      congr 1
      rw [ha]
      field_simp
    _ = _ := reciprocalChord_add_nat _ _

private theorem signed_reciprocal_chord (q a : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    1 / ‖1 - exp (2 * Real.pi * I * ((s * (a : ℕ) : ℤ) : ℂ) / q)‖ =
      reciprocalChord ((a : ℝ) / q) := by
  let x : ℝ := (s : ℝ) * ((a : ℝ) / q)
  have harg : 2 * Real.pi * I * ((s * (a : ℕ) : ℤ) : ℂ) / q =
      I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    dsimp [x]
    push_cast
    ring
  rw [harg, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  unfold reciprocalChord
  rw [one_div]
  rcases hs with rfl | rfl <;> simp [x]

private theorem sum_range_mul_residue (k r : ℕ) (F : ℕ → ℝ) :
    (∑ a ∈ range (k * r), F (a % r)) = (k : ℝ) * ∑ a ∈ range r, F (a % r) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      congr 1
      simp [Nat.add_mod]

private theorem sum_mul_permute {r u : ℕ} (hr : 0 < r) (hru : Nat.gcd r u = 1)
    (F : ℕ → ℝ) : (∑ a ∈ range r, F (a * u % r)) = ∑ a ∈ range r, F a := by
  let f (a : ℕ) := a * u % r
  have hinj : Set.InjOn f (range r) := by
    intro a ha b hb hab
    have h : a * u ≡ b * u [MOD r] := hab
    have hab' := h.cancel_right_of_coprime hru
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] using hab'
  have himage : (range r).image f = range r := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ hr)
    · rw [card_image_of_injOn hinj]
  calc
    _ = ∑ a ∈ (range r).image f, F a := (sum_image hinj).symm
    _ = _ := by rw [himage]

private theorem chord_le_inverse_min {r t : ℕ} (ht : 0 < t) (htr : t < r) :
    reciprocalChord ((t : ℝ) / r) ≤ (r : ℝ) / 4 * (↑(min t (r - t)) : ℝ)⁻¹ := by
  have hr : (0 : ℝ) < r := by exact_mod_cast ht.trans htr
  have hsmall (v : ℕ) (hv : v ≤ r - v) :
      2 * (v : ℝ) / r ≤ Real.sin (Real.pi * ((v : ℝ) / r)) := by
    have hv' : (v : ℝ) ≤ (r : ℝ) / 2 := by
      have hh : 2 * v ≤ r := by omega
      have hh' : (2 : ℝ) * v ≤ r := by exact_mod_cast hh
      linarith
    have hangle : Real.pi * ((v : ℝ) / r) ≤ Real.pi / 2 := by
      have hratio : (v : ℝ) / r ≤ 1 / 2 := (div_le_iff₀ hr).2 (by linarith)
      calc
        _ ≤ Real.pi * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hratio Real.pi_pos.le
        _ = _ := by ring
    have h := Real.mul_le_sin (by positivity) hangle
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have hreflect : Real.sin (Real.pi * ((t : ℝ) / r)) =
      Real.sin (Real.pi * ((r - t : ℕ) / (r : ℝ))) := by
    rw [Nat.cast_sub (Nat.le_of_lt htr)]
    rw [show Real.pi * (((r : ℝ) - t) / r) = Real.pi - Real.pi * ((t : ℝ) / r) by
      field_simp, Real.sin_pi_sub]
  have hmin : (0 : ℝ) < (min t (r - t) : ℕ) := by
    exact_mod_cast (lt_min ht (Nat.sub_pos_of_lt htr))
  have h : 2 * (min t (r - t) : ℕ) / (r : ℝ) ≤ |Real.sin (Real.pi * ((t : ℝ) / r))| := by
    by_cases hle : t ≤ r - t
    · rw [min_eq_left hle]
      exact (hsmall _ hle).trans (le_abs_self _)
    · rw [min_eq_right (Nat.le_of_not_ge hle)]
      have hv : r - t ≤ r - (r - t) := by omega
      rw [hreflect]
      exact (hsmall _ hv).trans (le_abs_self _)
  unfold reciprocalChord
  calc
    _ ≤ (4 * (min t (r - t) : ℕ) / (r : ℝ))⁻¹ := by
      have hlo : (0 : ℝ) < 4 * (min t (r - t) : ℕ) / (r : ℝ) := by positivity
      have hle : (4 : ℝ) * (min t (r - t) : ℕ) / (r : ℝ) ≤
          2 * |Real.sin (Real.pi * ((t : ℝ) / r))| := by
        calc
          _ = 2 * (2 * (min t (r - t) : ℕ) / (r : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
      exact (inv_le_inv₀ (hlo.trans_le hle) hlo).2 hle
    _ = _ := by field_simp

/-- If `g` is injective on `S` with values in `[1, m]`, then `∑ t ∈ S, (g t)⁻¹ ≤ harmonic m`. -/
private theorem sum_inv_le_harmonic_of_injOn {S : Finset ℕ} {g : ℕ → ℕ} {m : ℕ}
    (hinj : Set.InjOn g S) (hg : ∀ t ∈ S, g t ∈ Icc 1 m) :
    ∑ t ∈ S, ((g t : ℕ) : ℝ)⁻¹ ≤ (harmonic m : ℝ) := by
  have hH : ∑ t ∈ Icc 1 m, ((t : ℕ) : ℝ)⁻¹ = (harmonic m : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [← hH, ← sum_image (f := fun t : ℕ ↦ (t : ℝ)⁻¹) hinj]
  apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg)
  intro t _ _
  exact inv_nonneg.mpr (Nat.cast_nonneg t)

private theorem sum_inv_min_le (r : ℕ) :
    (∑ t ∈ Ico 1 r, (↑(min t (r - t)) : ℝ)⁻¹) ≤ 2 * (harmonic (r / 2) : ℝ) := by
  let m := r / 2
  let left := (Ico 1 r).filter (· ≤ m)
  let right := (Ico 1 r).filter (fun t ↦ ¬ t ≤ m)
  have hleft : ∑ t ∈ left, (↑(min t (r - t)) : ℝ)⁻¹ ≤ (harmonic m : ℝ) := by
    calc
      _ = ∑ t ∈ left, ((t : ℕ) : ℝ)⁻¹ := by
        refine sum_congr rfl fun t ht ↦ ?_
        have hh := (mem_filter.mp ht).2
        rw [min_eq_left (by dsimp [m] at hh; omega)]
      _ ≤ _ := by
        refine sum_inv_le_harmonic_of_injOn (g := fun t ↦ t) (Set.injOn_id _) fun t ht ↦ ?_
        have h := mem_filter.mp ht
        exact mem_Icc.mpr ⟨(mem_Ico.mp h.1).1, h.2⟩
  have hright : ∑ t ∈ right, (↑(min t (r - t)) : ℝ)⁻¹ ≤ (harmonic m : ℝ) := by
    have hinj : Set.InjOn (fun t : ℕ ↦ r - t) right := by
      intro a ha b hb h
      have ha' := (mem_Ico.mp (mem_filter.mp ha).1).2
      have hb' := (mem_Ico.mp (mem_filter.mp hb).1).2
      change r - a = r - b at h
      omega
    calc
      _ = ∑ t ∈ right, ((r - t : ℕ) : ℝ)⁻¹ := by
        refine sum_congr rfl fun t ht ↦ ?_
        have hh := (mem_filter.mp ht).2
        rw [min_eq_right (by dsimp [m] at hh; omega)]
      _ ≤ _ := by
        refine sum_inv_le_harmonic_of_injOn hinj fun t ht ↦ ?_
        have hh := mem_filter.mp ht
        have htr := (mem_Ico.mp hh.1).2
        dsimp [m] at hh ⊢
        exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← sum_filter_add_sum_filter_not (s := Ico 1 r) (p := (· ≤ m))]
  change (∑ t ∈ left, (↑(min t (r - t)) : ℝ)⁻¹) +
      (∑ t ∈ right, (↑(min t (r - t)) : ℝ)⁻¹) ≤ _
  linarith

private theorem sum_chord_bound {r : ℕ} (hr : 0 < r) :
    (∑ t ∈ range r, reciprocalChord ((t : ℝ) / r)) ≤ (r : ℝ) / 2 *
      Real.log (Real.exp 1 * r / 2) := by
  by_cases h : r = 1
  · subst r
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_div, reciprocalChord_zero,
      Nat.cast_one, mul_one]
    have hExp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hhalf_pos : (0 : ℝ) < (r / 2 : ℕ) := by
    exact_mod_cast (show 0 < r / 2 by omega)
  have hhalf_le : ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) / 2 := by
    have hcast : (2 : ℝ) * (r / 2 : ℕ) ≤ r := by
      exact_mod_cast (show 2 * (r / 2) ≤ r by omega)
    linarith
  have ha : (∑ t ∈ range r, reciprocalChord ((t : ℝ) / r)) =
      ∑ t ∈ Ico 1 r, reciprocalChord ((t : ℝ) / r) := by
    have hd : Ico 0 1 ∪ Ico 1 r = Ico 0 r := Ico_union_Ico_eq_Ico (by omega) hr
    rw [← Nat.Ico_zero_eq_range, ← hd, sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
    simp [reciprocalChord_zero]
  rw [ha]
  calc
    _ ≤ ∑ t ∈ Ico 1 r, (r : ℝ) / 4 * (↑(min t (r - t)) : ℝ)⁻¹ := by
      refine sum_le_sum fun t ht ↦ ?_
      exact chord_le_inverse_min (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
    _ = (r : ℝ) / 4 * ∑ t ∈ Ico 1 r, (↑(min t (r - t)) : ℝ)⁻¹ := by
      rw [mul_sum]
    _ ≤ (r : ℝ) / 4 * (2 * (harmonic (r / 2) : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (sum_inv_min_le r) (by positivity)
    _ = (r : ℝ) / 2 * harmonic (r / 2) := by ring
    _ ≤ (r : ℝ) / 2 * (1 + Real.log ((r : ℝ) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (harmonic_le_one_add_log (r / 2)).trans
        (add_le_add_right (Real.log_le_log hhalf_pos hhalf_le) 1)
    _ = _ := by
      rw [show Real.exp 1 * r / 2 = Real.exp 1 * ((r : ℝ) / 2) by ring,
        Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]

/-- **Sum of reciprocal distances from roots of unity to 1.** Let $q \ge 2$ and $\ell \ge 1$ be
integers, let $s \in \{1, -1\}$, and write $e_q(x) = e^{2\pi i x / q}$. Then
$$\sum_{0 \le a < q,\ q \nmid a\ell} \frac{1}{|1 - e_q(s a \ell)|} \le
\frac{q}{2} \log \frac{e q}{2 \gcd(\ell, q)} < \frac{q}{2} \log(e q).$$

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Lemma 6. -/
public theorem sum_inv_norm_one_sub_additive_character {q ℓ : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∑ a ∈ range q with ¬ q ∣ a * ℓ,
        1 / ‖1 - exp (2 * Real.pi * I * ((s * (a * ℓ : ℕ) : ℤ) : ℂ) / q)‖ ≤
      q / 2 * Real.log (Real.exp 1 * q / (2 * Nat.gcd ℓ q)) ∧
    q / 2 * Real.log (Real.exp 1 * q / (2 * Nat.gcd ℓ q)) < q / 2 * Real.log (Real.exp 1 * q) := by
  let d := Nat.gcd ℓ q
  let r := q / d
  let u := ℓ / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hℓ
  have hrq : r * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right ℓ q)
  have huℓ : u * d = ℓ := Nat.div_mul_cancel (Nat.gcd_dvd_left ℓ q)
  have hr : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hrq
    omega
  have hcop : Nat.gcd r u = 1 := by
    have h : Nat.gcd r u * d = 1 * d := by
      rw [← Nat.gcd_mul_right, hrq, huℓ, Nat.gcd_comm q ℓ, one_mul]
    exact Nat.eq_of_mul_eq_mul_right hd h
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) = (r : ℝ) * d := by exact_mod_cast hrq.symm
  have hfactor : Real.exp 1 * (q : ℝ) / (2 * d) = Real.exp 1 * r / 2 := by
    rw [hq']
    field_simp
  refine ⟨?_, ?_⟩
  · rw [sum_filter]
    calc
      _ = ∑ a ∈ range (d * r), reciprocalChord ((a * u % r : ℕ) / (r : ℝ)) := by
        rw [mul_comm d r, hrq]
        refine sum_congr rfl fun a _ ↦ ?_
        have hdiv : q ∣ a * ℓ ↔ r ∣ a * u := by
          rw [← hrq, ← huℓ, ← mul_assoc]
          exact Nat.mul_dvd_mul_iff_right hd
        by_cases h : r ∣ a * u
        · simp [hdiv, h, Nat.mod_eq_zero_of_dvd h, reciprocalChord_zero]
        · simp only [hdiv, h, not_false_eq_true, ite_true, signed_reciprocal_chord _ _ hs]
          have hratio : ((a * ℓ : ℕ) : ℝ) / q = ((a * u : ℕ) : ℝ) / r := by
            rw [← huℓ, hq']
            push_cast
            field_simp
          rw [hratio, reciprocalChord_nat_mod hr]
      _ = (d : ℝ) * ∑ a ∈ range r, reciprocalChord ((a * u % r : ℕ) / (r : ℝ)) := by
        let F (a : ℕ) := reciprocalChord ((a * u % r : ℕ) / (r : ℝ))
        have hh (a : ℕ) : F (a % r) = F a := by
          unfold F
          rw [(Nat.mod_modEq a r).mul_right u]
        simpa only [hh] using sum_range_mul_residue d r F
      _ = (d : ℝ) * ∑ a ∈ range r, reciprocalChord ((a : ℝ) / r) := by
        exact congrArg ((d : ℝ) * ·) (sum_mul_permute hr hcop fun a ↦ reciprocalChord ((a : ℝ) / r))
      _ ≤ (d : ℝ) * ((r : ℝ) / 2 * Real.log (Real.exp 1 * r / 2)) := by
        exact mul_le_mul_of_nonneg_left (sum_chord_bound hr) (by positivity)
      _ = _ := by rw [hfactor, hq']; ring
  · apply mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by positivity)
    have hden : (1 : ℝ) < 2 * d := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact div_lt_self (by positivity) hden

end MetaMathlibExt
