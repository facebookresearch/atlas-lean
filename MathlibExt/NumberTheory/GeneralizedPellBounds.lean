/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coordinate bounds for representatives of a generalized Pell equation

## References

* Keith Conrad, [*Pell's Equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
  31 January 2026 version, §3, Theorem 3.3, pp. 4–6, equation (3.1).
-/

namespace Pell

-- A pair of conjugates with product of absolute values LH: an interval for one bounds both.
private theorem conjugate_bounds {A B L H : ℝ} (hL : 0 < L) (hlo : L ≤ |A|) (hhi : |A| ≤ H)
    (hprod : |A| * |B| = L * H) :
    |A + B| ≤ L + H ∧ |A - B| ≤ L + H ∧ (0 < A * B → |A - B| ≤ H - L) := by
  have hA := hL.trans_le hlo
  have hB₁ : L ≤ |B| := by
    apply le_of_mul_le_mul_left (a := |A|) _ hA
    nlinarith [mul_le_mul_of_nonneg_right hhi hL.le]
  have hB₂ : |B| ≤ H := by
    apply le_of_mul_le_mul_left (a := |A|) _ hA
    nlinarith [mul_le_mul_of_nonneg_right hlo (hA.trans_le hhi).le]
  have hsum : |A| + |B| ≤ L + H := by
    apply le_of_mul_le_mul_left (a := |A|) _ hA
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  refine ⟨(abs_add_le ..).trans hsum, (abs_sub ..).trans hsum, fun h ↦ ?_⟩
  rcases mul_pos_iff.mp h with h | h
  · rw [abs_of_pos h.1] at hlo hhi
    rw [abs_of_pos h.2] at hB₁ hB₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_neg h.1] at hlo hhi
    rw [abs_of_neg h.2] at hB₁ hB₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem balance_zpow {v u r : ℝ} (hv : 0 < v) (hu : 1 < u) (hr : 0 < r) :
    ∃ k : ℤ, r / Real.sqrt u ≤ v / u ^ k ∧ v / u ^ k ≤ r * Real.sqrt u := by
  have hu₀ : 0 < u := zero_lt_one.trans hu
  have hs := Real.sqrt_pos.mpr hu₀
  obtain ⟨k, hlo, hhi⟩ := exists_mem_Ico_zpow (show 0 < v * Real.sqrt u / r by positivity) hu
  have hk := zpow_pos hu₀ k
  rw [zpow_add_one₀ hu₀.ne'] at hhi
  refine ⟨k, (div_le_div_iff₀ hs hk).mpr ?_, (div_le_iff₀ hk).mpr ?_⟩
  · simpa [mul_comm] using (le_div_iff₀ hr).mp hlo
  · have ht := (div_lt_iff₀ hr).mp hhi
    have he : u ^ k * u * r = (r * Real.sqrt u * u ^ k) * Real.sqrt u := by
      linear_combination -(u ^ k * r) * Real.sq_sqrt hu₀.le
    rw [he] at ht
    exact (lt_of_mul_lt_mul_right ht hs.le).le

/-- **Bounded representatives of generalized Pell solutions.** Let $d$ be a nonsquare integer
and $u=a+b\sqrt d$ with positive integers $a,b$ satisfying $a^2-db^2=1$. These conditions imply
$d>0$. Set $s=\sqrt u$ and $r=\sqrt{|N|}$. Each integral solution $x^2-dy^2=N\ne0$ has the form
$x+y\sqrt d=(X+Y\sqrt d)u^k$ for integers $k,X,Y$ with $X^2-dY^2=N$,
$|X|\le r(s+1/s)/2$ and $|Y|\le r(s+1/s)/(2\sqrt d)$. If $N>0$, the same representative
satisfies $|Y|\le\sqrt N(s-1/s)/(2\sqrt d)<\sqrt{Nu}/(2\sqrt d)$.

Source: Keith Conrad, *Pell's Equation, II*, §3, Theorem 3.3, pp. 4–6. -/
public theorem exists_bounded_generalized_solution {d N : ℤ} (hd' : ¬ IsSquare d)
    (ε : Solution₁ d) (ha : 0 < ε.x) (hb : 0 < ε.y) (hN : N ≠ 0) {x y : ℤ}
    (hxy : x ^ 2 - d * y ^ 2 = N) :
    let u : ℝ := ε.x + ε.y * Real.sqrt d
    let s := Real.sqrt u
    let r := Real.sqrt |(N : ℝ)|
    ∃ k X Y : ℤ, X ^ 2 - d * Y ^ 2 = N ∧
      (x : ℝ) + y * Real.sqrt d = (X + Y * Real.sqrt d) * u ^ k ∧
      |(X : ℝ)| ≤ r * (s + 1 / s) / 2 ∧ |(Y : ℝ)| ≤ r * (s + 1 / s) / (2 * Real.sqrt d) ∧
      (0 < N → |(Y : ℝ)| ≤ Real.sqrt N * (s - 1 / s) / (2 * Real.sqrt d) ∧
        Real.sqrt N * (s - 1 / s) / (2 * Real.sqrt d) < Real.sqrt (N * u) / (2 * Real.sqrt d)) := by
  intro u s r
  have hd : 0 < d := by
    have hd_ne : d ≠ 0 := fun h ↦ hd' ⟨0, by simp [h]⟩
    by_contra! h
    have hd_neg : d < 0 := lt_of_le_of_ne h hd_ne
    have hx : 1 ≤ ε.x ^ 2 := one_le_pow₀ (by omega)
    have hdy : d * ε.y ^ 2 < 0 := mul_neg_of_neg_of_pos hd_neg (pow_pos hb 2)
    nlinarith only [ε.prop, hx, hdy]
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  let f : ℤ√d →+* ℝ := Zsqrtd.lift ⟨Real.sqrt d, Real.mul_self_sqrt hd₀.le⟩
  let E : Solution₁ d →* ℝ := f.toMonoidHom.comp (unitary (ℤ√d)).subtype
  let w : ℤ√d := ⟨x, y⟩
  have hu : 1 < u := by
    have ha' : (1 : ℝ) ≤ ε.x := by exact_mod_cast (show 1 ≤ ε.x by omega)
    have hb' : (0 : ℝ) < ε.y := by exact_mod_cast hb
    exact lt_add_of_le_of_pos ha' (mul_pos hb' (Real.sqrt_pos.mpr hd₀))
  have hdS := Real.sqrt_pos.mpr hd₀
  have hs : 0 < s := Real.sqrt_pos.mpr (zero_lt_one.trans hu)
  have hs₂ : s ^ 2 = u := Real.sq_sqrt (zero_lt_one.trans hu).le
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hr : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr hNr)
  have hr₂ : r ^ 2 = |(N : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hwN : w.norm = N := by simpa only [w, Zsqrtd.norm_def, sq, mul_assoc] using hxy
  have hw : f w ≠ 0 := by
    have hinj : Function.Injective f := Zsqrtd.lift_injective _ fun n hn ↦ hd' ⟨n, hn⟩
    intro h
    have hw₀ := hinj (h.trans (map_zero f).symm)
    exact hN (by simpa [hw₀] using hwN.symm)
  obtain ⟨k, hlo, hhi⟩ := balance_zpow (abs_pos.mpr hw) hu hr
  let t := ε ^ (-k)
  let W : ℤ√d := w * (t : ℤ√d)
  have hW : f W = f w / u ^ k := by
    change f (w * (t : ℤ√d)) = _
    rw [map_mul, show f (t : ℤ√d) = E (ε ^ (-k)) from rfl, map_zpow, zpow_neg, div_eq_mul_inv]
    rfl
  have hnW : W.norm = N := by
    rw [show W = w * (t : ℤ√d) from rfl, Zsqrtd.norm_mul,
      Zsqrtd.norm_eq_one_iff_mem_unitary.mpr t.property, mul_one, hwN]
  have hWn : W.re ^ 2 - d * W.im ^ 2 = N := by simpa [Zsqrtd.norm_def, sq, mul_assoc] using hnW
  let A := f W
  let B : ℝ := W.re - W.im * Real.sqrt d
  have hAB : A * B = N := by
    change ((W.re : ℝ) + W.im * Real.sqrt d) * (W.re - W.im * Real.sqrt d) = _
    have he : (W.re : ℝ) ^ 2 - d * (W.im : ℝ) ^ 2 = N := by exact_mod_cast hWn
    linear_combination he - (W.im : ℝ) ^ 2 * Real.sq_sqrt hd₀.le
  have hk := zpow_pos (zero_lt_one.trans hu) k
  have habs : |A| = |f w| / u ^ k := by rw [show A = f W from rfl, hW, abs_div, abs_of_pos hk]
  have hprod : |A| * |B| = r / s * (r * s) := by
    rw [← abs_mul, hAB, ← hr₂]; field_simp
  have ⟨hplus, hminus, hsharp⟩ := conjugate_bounds (div_pos hr hs) (habs ▸ hlo) (habs ▸ hhi) hprod
  have hA : A = (W.re : ℝ) + W.im * Real.sqrt d := rfl
  have hplus' : A + B = 2 * W.re := by rw [hA]; dsimp [B]; ring
  have hminus' : A - B = 2 * (W.im * Real.sqrt d) := by rw [hA]; dsimp [B]; ring
  rw [hplus', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hplus
  have hdiff : |A - B| = 2 * |(W.im : ℝ)| * Real.sqrt d := by
    rw [hminus', abs_mul, abs_mul, abs_of_pos hdS, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [hdiff] at hminus hsharp
  have hadd : r * (s + 1 / s) = r / s + r * s := by ring
  have hsub : r * (s - 1 / s) = r * s - r / s := by ring
  refine ⟨k, W.re, W.im, hWn, ((eq_div_iff hk.ne').mp hW).symm, by rw [hadd]; linarith,
    (le_div_iff₀ (by positivity)).mpr (by rw [hadd]; linarith), ?_⟩
  intro hpos
  have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
  have hR : Real.sqrt N = r := by simp [r, abs_of_pos hpos']
  have := hsharp (hAB ▸ hpos')
  rw [hR, Real.sqrt_mul hpos'.le, hR, hsub]
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (sub_lt_self _ (div_pos hr hs))⟩

end Pell
