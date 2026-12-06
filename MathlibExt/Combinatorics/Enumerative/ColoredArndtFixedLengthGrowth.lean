/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ColoredArndtFixedLength
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-! # Growth of colored Arndt compositions of prescribed length -/

namespace MetaMathlibExt

open Filter Topology

private theorem arndt_floor_affine (t j : ℕ) :
    Tendsto (fun n : ℕ => ((((n - t) / 2 + j : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have cst (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lo := (cst (1 / 2)).sub ((cst (((t : ℝ) + 1) / 2)).mul hi)
  have up := (cst (1 / 2)).add ((cst (j : ℝ)).mul hi)
  simp only [mul_zero, sub_zero] at lo
  simp only [mul_zero, add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb : n ≤ 2 * ((n-t)/2+j) + (t+1) := by omega
    have hr : (n : ℝ) ≤ 2 * (((n-t)/2+j : ℕ) : ℝ) + ((t : ℝ)+1) := by exact_mod_cast hb
    apply (le_div_iff₀ hn').2
    change ((1/2 : ℝ) - (((t : ℝ)+1)/2) * (n : ℝ)⁻¹) * (n : ℝ) ≤ _
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hn'.ne', mul_one]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb : 2 * ((n-t)/2+j) ≤ n + 2*j := by omega
    have hr : 2 * (((n-t)/2+j : ℕ) : ℝ) ≤ (n : ℝ) + 2*(j : ℝ) := by exact_mod_cast hb
    apply (div_le_iff₀ hn').2
    change _ ≤ ((1/2 : ℝ) + (j : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hn'.ne', mul_one]
    linarith

private def ArndtMass (d : ℕ) (A : PowerSeries ℤ) (c : ℝ) : Prop :=
  ∀ t : ℕ, Tendsto (fun n : ℕ => ((PowerSeries.coeff (n-t) A : ℤ) : ℝ) / (n : ℝ)^d) atTop (𝓝 c)

private theorem arndt_mass_add {d : ℕ} {A B : PowerSeries ℤ} {a b : ℝ}
    (hA : ArndtMass d A a) (hB : ArndtMass d B b) : ArndtMass d (A+B) (a+b) := by
  intro t
  simpa [add_div] using (hA t).add (hB t)

private theorem arndt_coeff_succ_X (A : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff (m+1) (A*PowerSeries.X) = PowerSeries.coeff m A := by
  exact PowerSeries.coeff_succ_mul_X m A

private theorem arndt_mass_X {d : ℕ} {A : PowerSeries ℤ} {a : ℝ}
    (h : ArndtMass d A a) : ArndtMass d (A*PowerSeries.X) a := by
  intro t
  apply (h (t+1)).congr'
  filter_upwards [eventually_ge_atTop (t+1)] with n hn
  have hp : n-t = n-(t+1)+1 := by omega
  rw [hp, arndt_coeff_succ_X]

private theorem arndt_mass_Xpow {d : ℕ} {A : PowerSeries ℤ} {a : ℝ}
    (h : ArndtMass d A a) (r : ℕ) : ArndtMass d (A*PowerSeries.X^r) a := by
  induction r with
  | zero => simpa using h
  | succ r ih => simpa only [pow_succ, ← mul_assoc] using arndt_mass_X ih

private theorem arndt_mass_lin {d : ℕ} {A : PowerSeries ℤ} {a : ℝ}
    (h : ArndtMass d A a) (r : ℕ) : ArndtMass d (A*(1+PowerSeries.X)^r) (a*2^r) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    convert arndt_mass_add ih (arndt_mass_X ih) using 1 <;> simp only [pow_succ] <;> ring

private theorem arndt_mass_quad {d : ℕ} {A : PowerSeries ℤ} {a : ℝ}
    (h : ArndtMass d A a) (r : ℕ) :
    ArndtMass d (A*(PowerSeries.X^2+PowerSeries.X+2)^r) (a*4^r) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    convert arndt_mass_add (arndt_mass_add (arndt_mass_X (arndt_mass_X ih)) (arndt_mass_X ih))
      (arndt_mass_add ih ih) using 1 <;> simp only [pow_succ] <;> ring

private noncomputable def arndtK (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (((n/2+d).choose d : ℕ) : ℤ)

private theorem arndt_coeff_zero_X (A : PowerSeries ℤ) :
    PowerSeries.coeff 0 (A*PowerSeries.X) = 0 := by
  simp

private theorem arndtK_succ (d : ℕ) :
    arndtK (d+1) * (1-PowerSeries.X^2) = arndtK d := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [arndtK, PowerSeries.coeff_mk]
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
    let m := (n-2)/2
    have he : n/2 = m+1 := by dsimp [m]; omega
    rw [he]
    have hp : (m+1+(d+1)).choose (d+1) =
        (m+1+d).choose d + (m+(d+1)).choose (d+1) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Nat.choose_succ_succ (m+1+d) d
    rw [hp, Nat.cast_add]
    change (_ + _) - (((m+(d+1)).choose (d+1) : ℕ) : ℤ) = _
    ring
  · rw [ite_eq_right hn]
    have he : n/2 = 0 := by omega
    simp [he]

private theorem arndtK_base : arndtK 0 * (1-PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  cases n with
  | zero => simp [arndt_coeff_zero_X, arndtK]
  | succ n => simp [arndtK]

private theorem arndtK_mul (d : ℕ) :
    arndtK d * (1-PowerSeries.X^2)^(d+1) = 1+PowerSeries.X := by
  induction d with
  | zero =>
    rw [show (1-PowerSeries.X^2 : PowerSeries ℤ) = (1-PowerSeries.X)*(1+PowerSeries.X) by ring,
      pow_one, ← mul_assoc, arndtK_base, one_mul]
  | succ d ih =>
    calc
      _ = (arndtK (d+1) * (1-PowerSeries.X^2)) * (1-PowerSeries.X^2)^(d+1) := by rw [pow_succ]; ring
      _ = _ := by rw [arndtK_succ, ih]

private theorem arndt_asc_limit (t d : ℕ) :
    Tendsto (fun n : ℕ => ((((n-t)/2+1).ascFactorial d : ℕ) : ℝ) / (n:ℝ)^d)
      atTop (𝓝 ((1/2:ℝ)^d)) := by
  induction d with
  | zero => simp [Nat.ascFactorial]
  | succ d ih =>
    rw [pow_succ (1/2:ℝ)]
    apply (ih.mul (arndt_floor_affine t (d+1))).congr'
    filter_upwards with n
    rw [div_mul_div_comm, Nat.ascFactorial_succ, Nat.cast_mul, pow_succ]
    have he : (n-t)/2+1+d = (n-t)/2+(d+1) := by omega
    rw [he]
    ring

private theorem arndt_mass_K (d : ℕ) :
    ArndtMass d (arndtK d) ((1/2:ℝ)^d / (d.factorial:ℝ)) := by
  intro t
  apply ((arndt_asc_limit t d).div_const (d.factorial:ℝ)).congr'
  filter_upwards with n
  simp only [arndtK, PowerSeries.coeff_mk, Int.cast_natCast,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero d)
  change (((d.factorial:ℝ) * _) / _) / _ = _ / _
  calc
    _ = ((d.factorial:ℝ)/(d.factorial:ℝ)) * ((((n-t)/2+d).choose d : ℝ)/(n:ℝ)^d) := by ring
    _ = _ := by rw [div_self hf, one_mul]

private theorem arndt_scale (d h b : ℕ) (e : d = h + h + h + b) :
    (1/2:ℝ)^d / d.factorial * 4^h * 2^b = 1 / ((2:ℝ)^h*d.factorial) := by
  have e₁ : (2:ℝ)^d = 2^h*2^h*2^h*2^b := by rw [e]; simp only [pow_add]
  have e₂ : (4:ℝ)^h = (2:ℝ)^h*(2:ℝ)^h := by
    rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  have hf : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero d)
  rw [div_pow, one_pow, e₁, e₂]
  field_simp

/-- **Asymptotics of colored Arndt compositions with $k$ parts.** For every fixed $k \ge 1$, the
number $c(n, k)$ of colored Arndt compositions of $n$ with $k$ parts satisfies
$c(n, k) \sim \frac{n^{2k-1}}{2^{\lfloor k/2 \rfloor} (2k - 1)!}$ as $n \to \infty$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Corollary 20 (`jis-2025-25.3.6-cor-20`). -/
public theorem coloredArndtCount_isEquivalent (k : ℕ) (hk : 0 < k) :
    Asymptotics.IsEquivalent Filter.atTop (fun n => (coloredArndtCount n k : ℝ))
      fun n => (n : ℝ) ^ (2 * k - 1) / (2 ^ (k / 2) * (Nat.factorial (2 * k - 1) : ℝ)) := by
  let h := k/2
  let d := 2*k-1
  let b := d-3*h
  let y : PowerSeries ℤ := PowerSeries.X
  let A : PowerSeries ℤ := PowerSeries.mk fun n => (coloredArndtCount n k : ℤ)
  let N := y^(k+h)*(y^2+y+2)^h
  have e : d = h + h + h + b := by dsimp [d,h,b]; omega
  have ed : d+1 = 2*k := by dsimp [d]; omega
  have eb : 3*h+(b+1) = d+1 := by omega
  have hp : A*((1-y)^(2*k)*(1+y)^(3*h)) = N := coloredArndt_parts_mul k
  have hfac : ((1-y)^(2*k)*(1+y)^(3*h))*(1+y)^(b+1) = (1-y^2)^(d+1) := by
    rw [mul_assoc, ← pow_add, eb, ← ed, ← mul_pow]
    congr 1; ring
  have hnon : 1-y^2 ≠ 0 := by
    intro hz
    have he := congrArg (fun f : PowerSeries ℤ => PowerSeries.constantCoeff f) hz
    simp [y] at he
  have ha : A = (arndtK d * y^(k+h) * (y^2+y+2)^h) * (1+y)^b := by
    apply mul_right_cancel₀ (pow_ne_zero (d+1) hnon)
    calc
      A * _ = (A*((1-y)^(2*k)*(1+y)^(3*h))) * (1+y)^(b+1) := by
        rw [← hfac]
        exact (mul_assoc A _ _).symm
      _ = N*(1+y)^(b+1) := by rw [hp]
      _ = (arndtK d * (1-y^2)^(d+1)) * (N*(1+y)^b) := by rw [arndtK_mul, pow_succ]; ring
      _ = _ := by dsimp [N]; ring
  have hm := arndt_mass_lin (arndt_mass_quad (arndt_mass_Xpow (arndt_mass_K d) (k+h)) h) b
  rw [← ha, arndt_scale d h b e] at hm
  let c := (2:ℝ)^h*d.factorial
  have hc : 0 < c := by dsimp [c]; positivity
  have hnorm : Tendsto (fun n : ℕ => (coloredArndtCount n k : ℝ)/(n:ℝ)^d) atTop (𝓝 (1/c)) := by
    simpa [A,c] using hm 0
  have hz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^d / c ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact div_ne_zero (pow_ne_zero _ hn') hc.ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hz).2
  have hcst : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hlim := hnorm.mul hcst
  have hc' : (1:ℝ)/c*c=1 := by rw [one_div, inv_mul_cancel₀ hc.ne']
  rw [hc'] at hlim
  apply hlim.congr'
  filter_upwards with n
  change ((coloredArndtCount n k:ℝ)/(n:ℝ)^d)*c = (coloredArndtCount n k:ℝ)/((n:ℝ)^d/c)
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

end MetaMathlibExt
