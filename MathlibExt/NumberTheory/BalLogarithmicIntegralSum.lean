/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathlibExt.Analysis.Series.StolzCesaro

/-!
# Bal's logarithmic-integral sum

The increment of the comparison function on a unit interval is asymptotic to the summand
at its right endpoint. Stolz–Cesàro transfers this estimate to the partial sums.
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset Real
open scoped Topology

private noncomputable def weight (β x : ℝ) := x ^ (β - 1) / log x

private noncomputable def mainTerm (β x : ℝ) := x ^ β / (β * log x)

private lemma mainTerm_deriv {β x : ℝ} (hβ : 0 < β) (hx : 1 < x) :
    HasDerivAt (mainTerm β) (weight β x * (1 - (β * log x)⁻¹)) x := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hl := log_pos hx
  convert (hasDerivAt_rpow_const (p := β) (Or.inl hx₀.ne')).div
    ((hasDerivAt_log hx₀.ne').const_mul β) (mul_ne_zero hβ.ne' hl.ne') using 1
  · rfl
  · rw [weight, rpow_sub_one hx₀.ne']
    field_simp

/-- **A positive power grows faster than the logarithm.** For each real $\beta>0$,
$x^\beta/\log x$ tends to $+\infty$ as $x\to+\infty$. -/
public lemma _root_.Real.tendsto_rpow_div_log_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => x ^ β / log x) atTop atTop := by
  have h := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < log x / x ^ β := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (log_pos hx) (rpow_pos_of_pos (zero_lt_one.trans hx) _)
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h, hpos⟩)
  exact ht.congr fun x => by simp only [Function.comp_apply, inv_div]

private lemma unit_interval_equivalent {t : ℕ → ℝ}
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ t n ∧ t n ≤ n + 1) :
    t ~[atTop] (fun n : ℕ => (n : ℝ) + 1) := by
  apply isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_natCast_div_add_atTop (1 : ℝ))
    tendsto_const_nhds
  · filter_upwards [ht] with n hn using div_le_div_of_nonneg_right hn.1 (by positivity)
  · filter_upwards [ht] with n hn using (div_le_one (by positivity)).mpr hn.2

private lemma mainTerm_increment {β : ℝ} (hβ : 0 < β) :
    (fun n : ℕ => mainTerm β (n + 1) - mainTerm β n) ~[atTop]
      (fun n : ℕ => weight β (n + 1)) := by
  let b (n : ℕ) : ℝ := n + 1
  let E (x : ℝ) := 1 - (β * log x)⁻¹
  have hm (n : ℕ) (hn : 2 ≤ n) : ∃ t ∈ Set.Ioo (n : ℝ) (b n),
      weight β t * E t = mainTerm β (b n) - mainTerm β n := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_slope (mainTerm β) (fun x => weight β x * E x)
      (a := (n : ℝ)) (b := b n) (by simp [b])
      (fun x hx => (mainTerm_deriv hβ (hn'.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => mainTerm_deriv hβ (hn'.trans hx.1))
    exact ⟨t, ht, by simpa [b] using hd⟩
  choose point hpoint hdiff using hm
  let t (n : ℕ) := if h : 2 ≤ n then point n h else n
  have ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ t n ∧ t n ≤ b n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    simpa only [t, dite_eq_left hn] using ⟨(hpoint n hn).1.le, (hpoint n hn).2.le⟩
  have htb : t ~[atTop] b := unit_interval_equivalent ht
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (fun n => by simp [b])
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw : (fun n => weight β (t n)) ~[atTop] (fun n => weight β (b n)) :=
    (htb.rpow (r := β - 1) (fun n => by dsimp [b]; positivity)).div (htb.log hb)
  have he : Tendsto (fun n => E (t n)) atTop (𝓝 1) := by
    have hl := (tendsto_log_atTop.comp (htb.symm.tendsto_atTop hb)).const_mul_atTop hβ
    simpa [E, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp hl)
  have hprod := hw.mul ((isEquivalent_const_iff_tendsto one_ne_zero).mpr he)
  refine hprod.congr_left ?_ |>.congr_right (.of_forall fun n => mul_one _)
  filter_upwards [eventually_ge_atTop 2] with n hn
  simpa only [Pi.mul_apply, t, dite_eq_left hn] using hdiff n hn

/-- **A logarithmic-integral sum.** For every real $\beta > 0$,
$$\sum_{i=2}^{m} \frac{i^{\beta - 1}}{\log i} \sim \frac{m^\beta}{\beta \log m}$$
as $m \to \infty$ through the natural numbers.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Lemma 5 (`integers-2026-A116-lem-5`). -/
public theorem sum_rpow_div_log_isEquivalent {β : ℝ} (hβ : 0 < β) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => ∑ i ∈ Finset.Icc 2 m, (i : ℝ) ^ (β - 1) / Real.log i)
      (fun m : ℕ => (m : ℝ) ^ β / (β * Real.log m)) := by
  let S (n : ℕ) := ∑ i ∈ Icc 2 n, weight β i
  let A (n : ℕ) := mainTerm β n
  let d (f : ℕ → ℝ) (n : ℕ) := f (n + 1) - f n
  have hW : ∀ᶠ n : ℕ in atTop, 0 < weight β ((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (1 : ℝ) < n + 1 := by exact_mod_cast (by omega : 1 < n + 1)
    exact div_pos (rpow_pos_of_pos (by positivity) _) (log_pos hne)
  have hA : d A ~[atTop] (fun n : ℕ => weight β (n + 1)) := by
    simpa only [d, A, Nat.cast_add, Nat.cast_one] using mainTerm_increment hβ
  have hS : d S =ᶠ[atTop] (fun n : ℕ => weight β (n + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [d, S, sum_Icc_succ_top (by omega : 2 ≤ n + 1), add_sub_cancel_left,
      Nat.cast_add, Nat.cast_one]
  have hd := hA.eventually_pos hW
  have hratio := (isEquivalent_iff_tendsto_one (hd.mono fun _ => ne_of_gt)).mp
    (hS.trans_isEquivalent hA.symm)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  have hshift := tendsto_add_atTop_nat N
  have hmono : StrictMono (fun n => A (n + N)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    simpa only [Nat.succ_add, Nat.succ_eq_add_one] using sub_pos.mp (hN (n + N) (by omega))
  have htop : Tendsto A atTop atTop := by
    simpa only [A, mainTerm, Function.comp_def, div_div, mul_comm β] using
      ((tendsto_rpow_div_log_atTop hβ).atTop_div_const hβ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := stolz_cesaro (a := fun n => S (n + N)) hmono (htop.comp hshift) (by
      simpa only [Function.comp_def, Pi.div_apply, d, Nat.succ_add, Nat.succ_eq_add_one] using
        hratio.comp hshift)
  apply isEquivalent_of_tendsto_one
  exact (tendsto_add_atTop_iff_nat N).mp hlim

end MetaMathlibExt
