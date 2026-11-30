/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Identities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Props

/-!
# El Marraki (1995) explicit Mertens bounds (Sections 4 and 5)

Instantiates `el_marraki_prop5` and `el_marraki_prop7` across all six verified Section 4
induction steps and wires `el_marraki_prop8` and `el_marraki_prop10` into the Section 5
arbitrary-power induction:

* `el_marraki_thm2`: $|M(x)| \le 0.10917\, x / \log x$ for $x \ge 685$ (El Marraki 1995,
  Theorem 2), given Cohen–Dress–El Marraki's initial $|M(u)|$ bound and Schoenfeld's explicit
  $|\rho(v)|$ estimates.
* `el_marraki_thm3_cor`: $|M(x)| \le 362.7\, x / (\log x)^2$ for $x > 1$ (El Marraki 1995,
  Theorem 3 corollary).
* `mertens_all_powers_of_el_marraki_pnt`: Section 5 induction proving
  $|M(x)| = O_k(x / (\log x)^k)$ for every $k \in \mathbb{N}$ from any explicit
  zero-free-region PNT estimate of El Marraki's form (3.3).
-/

namespace MetaMathlibExt.ElMarraki

open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ### Elementary rational power & exponential helpers -/

private lemma abs_M_le_self {x : ℝ} (hx : 0 ≤ x) : |M x| ≤ x := by
  unfold M
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hsqf : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
          push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
        · have hμ0 : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [hsqf]
          simp [hμ0]
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

private lemma rpow_ge_of_pow_le {x c : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hq : 0 < q)
    (h : c ^ q ≤ x ^ p) : c ≤ x ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := Real.rpow_le_rpow (pow_nonneg hc q) h (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [← Real.rpow_natCast c q, ← Real.rpow_natCast x p,
      ← Real.rpow_mul hc, ← Real.rpow_mul hx] at h1
  have hqmul : (q : ℝ) * (1 / (q : ℝ)) = 1 := by field_simp
  have hpmul : (p : ℝ) * (1 / (q : ℝ)) = (p : ℝ) / (q : ℝ) := by ring
  rw [hqmul, Real.rpow_one, hpmul] at h1
  exact h1

private lemma rpow_le_of_le_pow {x c : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hq : 0 < q)
    (h : x ^ p ≤ c ^ q) : x ^ ((p : ℝ) / (q : ℝ)) ≤ c := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := Real.rpow_le_rpow (pow_nonneg hx p) h (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [← Real.rpow_natCast c q, ← Real.rpow_natCast x p,
      ← Real.rpow_mul hc, ← Real.rpow_mul hx] at h1
  have hqmul : (q : ℝ) * (1 / (q : ℝ)) = 1 := by field_simp
  have hpmul : (p : ℝ) * (1 / (q : ℝ)) = (p : ℝ) / (q : ℝ) := by ring
  rw [hqmul, Real.rpow_one, hpmul] at h1
  exact h1


private lemma rpow_ge_of_pow_le_eq {x c e : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hq : 0 < q)
    (he : e = (p : ℝ) / (q : ℝ)) (h : c ^ q ≤ x ^ p) : c ≤ x ^ e :=
  he ▸ rpow_ge_of_pow_le hx hc hq h

private lemma rpow_le_of_le_pow_eq {x c e : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hq : 0 < q)
    (he : e = (p : ℝ) / (q : ℝ)) (h : x ^ p ≤ c ^ q) : x ^ e ≤ c :=
  he ▸ rpow_le_of_le_pow hx hc hq h

private lemma pi_sq_gt : (9.8696 : ℝ) < Real.pi ^ 2 := by
  have h := Real.pi_gt_d6
  nlinarith

private lemma exp_ge_of_pow_le {t c : ℝ} {n : ℕ} (ht : (n : ℝ) ≤ t)
    (h : c ≤ (5 / 2 : ℝ) ^ n) : c ≤ Real.exp t := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (5 / 2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) he1 n
  have h2 : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have h3 : Real.exp (n : ℝ) ≤ Real.exp t := Real.exp_le_exp.mpr ht
  linarith

private lemma exp_ge_of_pow_le_27 {t c : ℝ} {n : ℕ} (ht : (n : ℝ) ≤ t)
    (h : c ≤ (27 / 10 : ℝ) ^ n) : c ≤ Real.exp t := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (27 / 10 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) he1 n
  have h2 : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have h3 : Real.exp (n : ℝ) ≤ Real.exp t := Real.exp_le_exp.mpr ht
  linarith

private lemma log_gt_of_exp_lt {d c : ℝ} (_hd : 0 < d) (h : Real.exp c < d) : c < Real.log d := by
  have := Real.log_lt_log (Real.exp_pos c) h
  rwa [Real.log_exp] at this

private lemma log_ge_sub_div {t : ℝ} (ht : 1 ≤ t) : 1 - 1 / t ≤ Real.log t := by
  have ht0 : 0 < t := by linarith
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)
  rw [Real.log_div one_ne_zero ht0.ne', Real.log_one] at h
  linarith

/-! ### Master Induction Step (`el_marraki_step`) & Stitching Helper (`el_marraki_stitch`) -/

/-- Combines `el_marraki_prop5` (at `T0` and `T`) with `el_marraki_prop7` (at `C = exp T0`)
into a single reusable step from `|M(u)| ≤ A u / (log u)^α` to
`|M(x)| ≤ target * x / (log x)^{((α + 1) * β) / (β + 1)}` for all `x ≥ exp T`. -/
private lemma el_marraki_step {α β A B D u0 v0 T0 T K_C eps0_ub eps_ub target : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α < β)
    (hA : 0 < A) (hB : 0 < B) (hD1 : 1 < D) (hKC : 0 ≤ K_C)
    (heps_pos : 0 < eps_ub) (heps_le : eps_ub ≤ eps0_ub)
    (hM : ∀ u, u0 ≤ u → |M u| ≤ A * u / (Real.log u) ^ α)
    (hrho : ∀ v, v0 ≤ v → |rho v| ≤ B * v / (Real.log v) ^ β)
    (hT0_e : Real.exp 1 < T0) (hT0_le : T0 ≤ 0.9 * T)
    (hβT0 : β ≤ T0)
    (haT : 10 * ((α + 1) * β / (β + 1)) ≤ T)
    (hMC : |M (Real.exp T0)| ≤ K_C * Real.exp T0)
    (hTmin0 : 0.8 * B ≤ A * D ^ β * Real.log D * T0 ^ ((β - α) / (β + 1)))
    (hq0_lt : D / T0 ^ ((β - α) / (β + 1)) < 1)
    (hF0_le : elMarrakiF A B α β D 0 ≤ eps_ub)
    (hFT_le : elMarrakiF A B α β D (D / T ^ ((β - α) / (β + 1))) ≤ eps_ub)
    (hFT0_le : elMarrakiF A B α β D (D / T0 ^ ((β - α) / (β + 1))) ≤ eps0_ub)
    (hy20 : 20 ≤ D * T0 ^ ((α + 1) / (β + 1)))
    (hv0 : v0 ≤ Real.exp (D * T0 ^ ((α + 1) / (β + 1))))
    (hxy1600 : 1600 ≤ Real.exp ((1 - D / T0 ^ ((β - α) / (β + 1))) * T0))
    (hu0 : u0 ≤ Real.exp ((1 - D / T0 ^ ((β - α) / (β + 1))) * T0))
    (h2_lb : 2.5 * A ≤ ((1 - D / T0 ^ ((β - α) / (β + 1))) * T0) ^ α)
    (h1_lb : T0 ^ β < 0.034 * B * Real.exp T0)
    (heps'_le :
      eps_ub +
        (K_C + eps0_ub / T0 ^ ((α + 1) * β / (β + 1))) *
          (T ^ ((α + 1) * β / (β + 1)) / Real.exp (T - T0)) +
        eps0_ub * T ^ ((α + 1) * β / (β + 1)) /
          (T0 ^ ((α + 1) * β / (β + 1) + 1) * Real.exp (T / 10)) +
        eps0_ub / (T * (0.9 : ℝ) ^ ((α + 1) * β / (β + 1) + 1)) ≤ target) :
    ∀ x, Real.exp T ≤ x → |M x| ≤ target * x / (Real.log x) ^ ((α + 1) * β / (β + 1)) := by
  have hT0_pos : 0 < T0 := lt_trans (Real.exp_pos 1) hT0_e
  have hT0_le_T : T0 ≤ T := by linarith
  have hTe : Real.exp 1 < T := lt_of_lt_of_le hT0_e hT0_le_T
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) hTe
  have hD_pos : 0 < D := by linarith
  have heps0_pos : 0 < eps0_ub := lt_of_lt_of_le heps_pos heps_le
  set a : ℝ := (α * β - 1) / (β + 1)
  have ha1_eq : a + 1 = (α + 1) * β / (β + 1) := by simp only [a]; field_simp; ring
  have ha2_eq : a + 2 = (α + 1) * β / (β + 1) + 1 := by linarith
  have ha_gt : -1 < a := by
    have : 0 < (α + 1) * β / (β + 1) := by positivity
    linarith
  -- Helper: check all Prop 5 side conditions for any `x ≥ exp T0`
  have hside : ∀ x : ℝ, Real.exp T0 ≤ x →
      Real.exp 20 ≤ Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))) ∧
      1600 ≤ x / Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))) ∧
      u0 ≤ x / Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))) ∧
      v0 ≤ Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))) ∧
      1 / (2 * x) < 0.017 * B / (D * (Real.log x) ^ ((α + 1) / (β + 1))) ^ β ∧
      2.5 * A ≤ (Real.log (x / Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))))) ^ α := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos T0) hx
    have hlogx_ge : T0 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos T0) hx; rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hT0_pos hlogx_ge
    set L : ℝ := D * (Real.log x) ^ ((α + 1) / (β + 1))
    have hL_ge : D * T0 ^ ((α + 1) / (β + 1)) ≤ L := by
      simp only [L]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT0_pos.le hlogx_ge (by positivity)) hD_pos.le
    have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) hL_ge
    have hL_div : L / Real.log x = D / (Real.log x) ^ ((β - α) / (β + 1)) := by
      simp only [L]
      have hexp : (α + 1) / (β + 1) - 1 = -((β - α) / (β + 1)) := by field_simp; ring
      have hr : (Real.log x) ^ ((α + 1) / (β + 1)) / Real.log x =
          ((Real.log x) ^ ((β - α) / (β + 1)))⁻¹ := by
        rw [← Real.rpow_neg hlogx_pos.le, ← hexp, Real.rpow_sub hlogx_pos, Real.rpow_one]
      calc D * (Real.log x) ^ ((α + 1) / (β + 1)) / Real.log x
          = D * ((Real.log x) ^ ((α + 1) / (β + 1)) / Real.log x) := by ring
        _ = D * ((Real.log x) ^ ((β - α) / (β + 1)))⁻¹ := by rw [hr]
        _ = D / (Real.log x) ^ ((β - α) / (β + 1)) := by rw [← div_eq_mul_inv]
    have hq_le : L / Real.log x ≤ D / T0 ^ ((β - α) / (β + 1)) := by
      rw [hL_div]
      exact div_le_div_of_nonneg_left hD_pos.le (Real.rpow_pos_of_pos hT0_pos _)
        (Real.rpow_le_rpow hT0_pos.le hlogx_ge (by positivity))
    have hL_lt : L < Real.log x := by
      have : L / Real.log x < 1 := lt_of_le_of_lt hq_le hq0_lt
      exact (div_lt_one hlogx_pos).mp this
    have hlogxy_ge : (1 - D / T0 ^ ((β - α) / (β + 1))) * T0 ≤ Real.log (x / Real.exp L) := by
      rw [Real.log_div hx_pos.ne' (Real.exp_pos L).ne', Real.log_exp]
      have h1 : (1 - D / T0 ^ ((β - α) / (β + 1))) * Real.log x ≤ Real.log x - L := by
        have hmul := mul_le_mul_of_nonneg_right hq_le hlogx_pos.le
        have hcancel : L / Real.log x * Real.log x = L := div_mul_cancel₀ L hlogx_pos.ne'
        linarith
      have h2 : (1 - D / T0 ^ ((β - α) / (β + 1))) * T0 ≤
          (1 - D / T0 ^ ((β - α) / (β + 1))) * Real.log x :=
        mul_le_mul_of_nonneg_left hlogx_ge (by linarith)
      linarith
    have hxy_ge : Real.exp ((1 - D / T0 ^ ((β - α) / (β + 1))) * T0) ≤ x / Real.exp L := by
      have hpos : 0 < x / Real.exp L := div_pos hx_pos (Real.exp_pos L)
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hlogxy_ge
    have h1_ok : 1 / (2 * x) < 0.017 * B / L ^ β := by
      have hLβ_le : L ^ β ≤ (Real.log x) ^ β := Real.rpow_le_rpow hL_pos.le hL_lt.le hβ.le
      have hanti := antitoneOn_log_rpow_div_rpow hβ one_pos (by linarith)
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      dsimp only at hanti
      rw [Real.log_exp, Real.rpow_one, Real.rpow_one] at hanti
      have hfrac_lt : (Real.log x) ^ β / x < 0.034 * B := by
        have hT_lt : T0 ^ β / Real.exp T0 < 0.034 * B :=
          (div_lt_iff₀ (Real.exp_pos T0)).mpr h1_lb
        exact lt_of_le_of_lt hanti hT_lt
      have hL_div_lt : L ^ β / (2 * x) < 0.017 * B := by
        have h1 : L ^ β / x ≤ (Real.log x) ^ β / x := div_le_div_of_nonneg_right hLβ_le hx_pos.le
        have h2 : L ^ β / (2 * x) = (L ^ β / x) / 2 := by ring
        linarith
      rw [div_lt_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hL_pos β)]
      have hm := (div_lt_iff₀ (by positivity : 0 < 2 * x)).mp hL_div_lt
      linarith
    refine ⟨Real.exp_le_exp.mpr (le_trans hy20 hL_ge),
      le_trans hxy1600 hxy_ge,
      le_trans hu0 hxy_ge,
      le_trans hv0 (Real.exp_le_exp.mpr hL_ge),
      h1_ok,
      le_trans h2_lb (Real.rpow_le_rpow (by nlinarith) hlogxy_ge hα)⟩
  -- Apply Prop 5 at `T0` for all `u ≥ exp T0`
  have hN_C : ∀ u, Real.exp T0 ≤ u → |N u| ≤ eps0_ub * u / (Real.log u) ^ a := by
    intro u hu
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hside u hu
    have hp5 := el_marraki_prop5 hα hβ hαβ hA hB hD1 hM hrho hT0_e hTmin0 hq0_lt hu
      s1 s2 s3 s4 s5 s6
    have hmax_le : max (elMarrakiF A B α β D 0)
        (elMarrakiF A B α β D (D / T0 ^ ((β - α) / (β + 1)))) ≤ eps0_ub :=
      max_le (le_trans hF0_le heps_le) hFT0_le
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos T0) hu
    have hlogu_pos : 0 < Real.log u := by
      have := Real.log_le_log (Real.exp_pos T0) hu; rw [Real.log_exp] at this; linarith
    have hscale : max (elMarrakiF A B α β D 0)
          (elMarrakiF A B α β D (D / T0 ^ ((β - α) / (β + 1)))) * u / (Real.log u) ^ a ≤
        eps0_ub * u / (Real.log u) ^ a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmax_le hu_pos.le)
        (Real.rpow_pos_of_pos hlogu_pos a).le
    exact le_trans hp5.le hscale
  -- Apply Prop 5 at `T` for all `u ≥ exp T`
  have hN_T : ∀ u, Real.exp T ≤ u → |N u| ≤ eps_ub * u / (Real.log u) ^ a := by
    intro u hu
    have hu0' : Real.exp T0 ≤ u := le_trans (Real.exp_le_exp.mpr hT0_le_T) hu
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hside u hu0'
    have hTmin : 0.8 * B ≤ A * D ^ β * Real.log D * T ^ ((β - α) / (β + 1)) := by
      have hpow := Real.rpow_le_rpow hT0_pos.le hT0_le_T (by positivity : 0 ≤ (β - α) / (β + 1))
      have hfac_nn : 0 ≤ A * D ^ β * Real.log D := by
        have : 0 < Real.log D := Real.log_pos hD1; positivity
      exact le_trans hTmin0 (mul_le_mul_of_nonneg_left hpow hfac_nn)
    have hqT_lt : D / T ^ ((β - α) / (β + 1)) < 1 := by
      have hle : D / T ^ ((β - α) / (β + 1)) ≤ D / T0 ^ ((β - α) / (β + 1)) :=
        div_le_div_of_nonneg_left hD_pos.le (Real.rpow_pos_of_pos hT0_pos _)
          (Real.rpow_le_rpow hT0_pos.le hT0_le_T (by positivity))
      exact lt_of_le_of_lt hle hq0_lt
    have hp5 := el_marraki_prop5 hα hβ hαβ hA hB hD1 hM hrho hTe hTmin hqT_lt hu
      s1 s2 s3 s4 s5 s6
    have hmax_le : max (elMarrakiF A B α β D 0)
        (elMarrakiF A B α β D (D / T ^ ((β - α) / (β + 1)))) ≤ eps_ub :=
      max_le hF0_le hFT_le
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos T) hu
    have hlogu_pos : 0 < Real.log u := by
      have := Real.log_le_log (Real.exp_pos T) hu; rw [Real.log_exp] at this; linarith
    have hscale : max (elMarrakiF A B α β D 0)
          (elMarrakiF A B α β D (D / T ^ ((β - α) / (β + 1)))) * u / (Real.log u) ^ a ≤
        eps_ub * u / (Real.log u) ^ a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmax_le hu_pos.le)
        (Real.rpow_pos_of_pos hlogu_pos a).le
    exact le_trans hp5.le hscale
  -- Apply Prop 7 at `C = exp T0`
  intro x hxT
  have hC1 : 1 < Real.exp T0 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hT0_pos
  have hp7 := el_marraki_prop7 ha_gt hC1 hKC heps0_pos heps_pos
    (by rwa [Real.log_exp]) (by rw [ha1_eq]; exact haT) hMC hN_C hN_T hxT
  rw [Real.log_exp, ha1_eq, ha2_eq] at hp7
  have hexp_ratio : Real.exp T0 * T ^ ((α + 1) * β / (β + 1)) / Real.exp T =
      T ^ ((α + 1) * β / (β + 1)) / Real.exp (T - T0) := by
    rw [Real.exp_sub]; field_simp [(Real.exp_pos T).ne', (Real.exp_pos T0).ne']
  rw [hexp_ratio] at hp7
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos T) hxT
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log (Real.exp_pos T) hxT; rw [Real.log_exp] at this; linarith
  have hscale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right heps'_le hx_pos.le)
    (Real.rpow_pos_of_pos hlogx_pos ((α + 1) * β / (β + 1))).le
  exact le_trans hp7 hscale

/-- Stitches `|M x| ≤ A x / (log x)^α` on `[u0, exp T]` with `|M x| ≤ C x / (log x)^γ` on
`[exp T, ∞)` when `α ≤ γ` and `A * T^(γ - α) ≤ C`. -/
private lemma el_marraki_stitch {α γ A C u0 T : ℝ}
    (hαγ : α ≤ γ) (hA : 0 ≤ A) (hu0 : 1 < u0) (_hT : 0 < T)
    (hoverlap : A * T ^ (γ - α) ≤ C)
    (hleft : ∀ x, u0 ≤ x → |M x| ≤ A * x / (Real.log x) ^ α)
    (hright : ∀ x, Real.exp T ≤ x → |M x| ≤ C * x / (Real.log x) ^ γ) :
    ∀ x, u0 ≤ x → |M x| ≤ C * x / (Real.log x) ^ γ := by
  intro x hx
  by_cases hT_le : Real.exp T ≤ x
  · exact hright x hT_le
  · push Not at hT_le
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le hu0 hx)
    have hlogx_le : Real.log x ≤ T := by
      have := Real.log_le_log hx_pos hT_le.le; rwa [Real.log_exp] at this
    have hpow_le : (Real.log x) ^ (γ - α) ≤ T ^ (γ - α) :=
      Real.rpow_le_rpow hlogx_pos.le hlogx_le (by linarith)
    have hsplit : (Real.log x) ^ γ = (Real.log x) ^ α * (Real.log x) ^ (γ - α) := by
      rw [← Real.rpow_add hlogx_pos]; congr 1; ring
    have h1 := hleft x hx
    have h2 : A * x / (Real.log x) ^ α = (A * (Real.log x) ^ (γ - α)) * x / (Real.log x) ^ γ := by
      rw [hsplit]
      have hp1 : (Real.log x) ^ α ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos α).ne'
      have hp2 : (Real.log x) ^ (γ - α) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
      field_simp
    have h3 : A * (Real.log x) ^ (γ - α) ≤ C :=
      le_trans (mul_le_mul_of_nonneg_left hpow_le hA) hoverlap
    rw [h2] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hx_pos.le)
      (Real.rpow_pos_of_pos hlogx_pos γ).le)

/-! ### The Six Verified El Marraki Induction Steps -/

/-- **Step 1 (`α = 0 → 1/2`, El Marraki Theorem 1 on `[2160535, ∞)`):**
From `|M(u)| ≤ u / 4345` (`u ≥ 2160535`) and Schoenfeld `|ρ(v)| ≤ 0.00776291 v / log v` (`v > exp
22`),
proves `|M(x)| ≤ 0.002969 x / (log x)^{1/2}` for all `x ≥ 2160535`. -/
private theorem el_marraki_step1
    (hM0 : ∀ u, 2160535 ≤ u → |M u| ≤ u / 4345)
    (hρ1 : ∀ v, Real.exp 22 < v → |rho v| ≤ 0.00776291 * v / Real.log v) :
    ∀ x, 2160535 ≤ x → |M x| ≤ 0.002969 * x / (Real.log x) ^ (1 / 2 : ℝ) := by
  have hM0' : ∀ u, (2160535 : ℝ) ≤ u → |M u| ≤ (1 / 4345 : ℝ) * u / (Real.log u) ^ (0 : ℝ) := by
    intro u hu; rw [Real.rpow_zero, div_one]; linarith [hM0 u hu]
  have hρ1' : ∀ v, Real.exp 23 ≤ v → |rho v| ≤ 0.00776291 * v / (Real.log v) ^ (1 : ℝ) := by
    intro v hv; rw [Real.rpow_one]
    exact hρ1 v (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hv)
  -- Rational power bounds at T = 166.4, T0 = 149.76, D = 3.202
  have hT_lo : (12.8996 : ℝ) ≤ (166.4 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 166.4) (c := 12.8996) (e := ((1 - 0 : ℝ) / (1 + 1))) (p :=
      1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_hi : (166.4 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1)) ≤ 12.8997 := by
    exact rpow_le_of_le_pow_eq (x := 166.4) (c := 12.8997) (e := ((1 - 0 : ℝ) / (1 + 1))) (p :=
      1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_lo : (12.2376 : ℝ) ≤ (149.76 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 149.76) (c := 12.2376) (e := ((1 - 0 : ℝ) / (1 + 1))) (p :=
      1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_hi : (149.76 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1)) ≤ 12.2377 := by
    exact rpow_le_of_le_pow_eq (x := 149.76) (c := 12.2377) (e := ((1 - 0 : ℝ) / (1 + 1))) (p :=
      1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlogD : (1 : ℝ) < Real.log 3.202 :=
    log_gt_of_exp_lt (by norm_num) (by linarith [Real.exp_one_lt_d9])
  have hpi2 := pi_sq_gt
  have hF0 : elMarrakiF (1 / 4345) 0.00776291 0 1 3.202 0 ≤ 0.0029478 := by
    simp only [elMarrakiF, sub_zero, Real.rpow_zero, div_one, Real.rpow_one, mul_one]
    have hdiv : 6 * (0.00776291 : ℝ) / (Real.pi ^ 2 * 3.202) <
        6 * 0.00776291 / (9.8696 * 3.202) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hF_dec : ∀ q : ℝ, 0 ≤ q →
      elMarrakiF (1 / 4345) 0.00776291 0 1 3.202 q ≤
        elMarrakiF (1 / 4345) 0.00776291 0 1 3.202 0 := by
    intro q hq
    simp only [elMarrakiF, sub_zero, Real.rpow_zero, div_one, Real.rpow_one, mul_one]
    have : 0 ≤ 6 * (0.00776291 : ℝ) / (Real.pi ^ 2 * 3.202) := by positivity
    nlinarith
  have hq0_ub : (3.202 : ℝ) / (149.76 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1)) ≤ 0.262 := by
    have h1 : (3.202 : ℝ) / (149.76 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1)) ≤ 3.202 / 12.2376 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT0_lo
    linarith
  have hexp16 : (1.4e7 : ℝ) ≤ Real.exp (166.4 - 149.76) := by
    have h1 : (1.4e7 : ℝ) ≤ Real.exp 16.64 := by
      have hrem : (1.85 : ℝ) ≤ Real.exp (0.64 : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.64) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, zero_add] at hs
        norm_num at hs ⊢; linarith
      have hsplit : Real.exp 16.64 = Real.exp 16 * Real.exp 0.64 := by rw [← Real.exp_add]; norm_num
      have he16 := exp_ge_of_pow_le_27 (t := 16) (n := 16) (c := 7.9e6) (by norm_num) (by norm_num)
      rw [hsplit]; nlinarith
    have heq : (166.4 : ℝ) - 149.76 = 16.64 := by norm_num
    rwa [heq]
  have h09_lo : (0.8538 : ℝ) ≤ (0.9 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1) + 1) := by
    exact rpow_ge_of_pow_le_eq (x := 0.9) (c := 0.8538) (e :=
      ((0 + 1 : ℝ) * 1 / (1 + 1) + 1)) (p := 3) (q :=
        2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstep : ∀ x, Real.exp 166.4 ≤ x → |M x| ≤
    0.002969 * x / (Real.log x) ^ ((0 + 1 : ℝ) * 1 / (1 + 1)) :=
    el_marraki_step (α := 0) (β := 1) (A := 1 / 4345) (B := 0.00776291) (D := 3.202)
      (u0 := 2160535) (v0 := Real.exp 23) (T0 := 149.76) (T := 166.4)
      (K_C := 1 / 4345) (eps0_ub := 0.0029478) (eps_ub := 0.0029478) (target := 0.002969)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hM0' hρ1'
      (by linarith [Real.exp_one_lt_d9]) (by norm_num) (by norm_num) (by norm_num)
      (by
        have hge : (2160535 : ℝ) ≤ Real.exp 149.76 :=
          exp_ge_of_pow_le (n := 16) (by norm_num) (by norm_num)
        linarith [hM0 (Real.exp 149.76) hge])
      (by
        rw [Real.rpow_one]
        have hm1 : (1 / 4345 : ℝ) * 3.202 * 1 ≤ (1 / 4345 : ℝ) * 3.202 * Real.log 3.202 := by
          nlinarith
        have hm2 := mul_le_mul hm1 hT0_lo (by norm_num) (by positivity)
        linarith)
      (by linarith)
      hF0
      (le_trans (hF_dec _ (by positivity)) hF0)
      (le_trans (hF_dec _ (by positivity)) hF0)
      (by
        have heq : ((0 + 1 : ℝ) / (1 + 1)) = (1 - 0 : ℝ) / (1 + 1) := by norm_num
        rw [heq]; linarith)
      (by
        apply Real.exp_le_exp.mpr
        have heq : ((0 + 1 : ℝ) / (1 + 1)) = (1 - 0 : ℝ) / (1 + 1) := by norm_num
        rw [heq]; linarith)
      (by
        have h1 : (16 : ℝ) ≤ (1 - 3.202 / (149.76 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1))) * 149.76 := by
          linarith
        exact exp_ge_of_pow_le (n := 16) h1 (by norm_num))
      (by
        have h1 : (16 : ℝ) ≤ (1 - 3.202 / (149.76 : ℝ) ^ ((1 - 0 : ℝ) / (1 + 1))) * 149.76 := by
          linarith
        exact exp_ge_of_pow_le (n := 16) h1 (by norm_num))
      (by rw [Real.rpow_zero]; norm_num)
      (by
        rw [Real.rpow_one]
        have he := exp_ge_of_pow_le (t := 149.76) (n := 22) (c := 1e8) (by norm_num) (by norm_num)
        linarith)
      (by
        have hexp_eq : ((0 + 1 : ℝ) * 1 / (1 + 1)) = (1 - 0 : ℝ) / (1 + 1) := by norm_num
        have hT0_pow32 : (1800 : ℝ) ≤ (149.76 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1) + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, hexp_eq]; nlinarith
        have hterm1 : (1 / 4345 + 0.0029478 / (149.76 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1))) *
            ((166.4 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1)) / Real.exp (166.4 - 149.76)) ≤ 1e-9 := by
          have ha : (0.0029478 : ℝ) / (149.76 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1)) ≤
            0.0029478 / 12.2376 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by rwa [hexp_eq])
          have hb : (166.4 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1)) / Real.exp (166.4 - 149.76) ≤
            12.8997 / 1.4e7 :=
            div_le_div₀ (by norm_num) (by rwa [hexp_eq]) (by norm_num) hexp16
          have hm := mul_le_mul (by linarith : (1 / 4345 : ℝ) + 0.0029478 / (149.76 : ℝ) ^ ((0 +
            1 : ℝ) * 1 / (1 + 1)) ≤ 0.0005)
            hb (by positivity) (by norm_num)
          linarith
        have hterm2 : 0.0029478 * (166.4 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1)) /
            ((149.76 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1) + 1) * Real.exp (166.4 / 10)) ≤ 1e-10 := by
          have he10 : (1.4e7 : ℝ) ≤ Real.exp (166.4 / 10) := by
            have : (166.4 : ℝ) / 10 = 166.4 - 149.76 := by norm_num
            rwa [this]
          have hnum : 0.0029478 * (166.4 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1)) ≤
            0.0029478 * 12.8997 := by
            rw [hexp_eq]; nlinarith
          have hden : (1800 : ℝ) * 1.4e7 ≤
            (149.76 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1) + 1) * Real.exp (166.4 / 10) :=
            mul_le_mul hT0_pow32 he10 (by norm_num) (by positivity)
          have hd := div_le_div₀ (by norm_num) hnum (by positivity) hden
          linarith
        have hterm3 : 0.0029478 / (166.4 * (0.9 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1) + 1)) ≤
          0.0000208 := by
          have hd : 0.0029478 / (166.4 * (0.9 : ℝ) ^ ((0 + 1 : ℝ) * 1 / (1 + 1) + 1)) ≤
            0.0029478 / (166.4 * 0.8538) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
          linarith
        linarith)
  have hstep' : ∀ x, Real.exp 166.4 ≤ x → |M x| ≤ 0.002969 * x / (Real.log x) ^ (1 / 2 : ℝ) := by
    have he : ((0 + 1 : ℝ) * 1 / (1 + 1)) = 1 / 2 := by norm_num
    intro x hx; rw [← he]; exact hstep x hx
  exact el_marraki_stitch (α := 0) (γ := 1 / 2) (A := 1 / 4345) (C := 0.002969)
    (u0 := 2160535) (T := 166.4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have heq : (1 / 2 : ℝ) - 0 = (1 - 0 : ℝ) / (1 + 1) := by norm_num
      rw [heq]; linarith)
    hM0' hstep'

set_option maxHeartbeats 400000 in
-- Multi-stage explicit numerical interval verification.
/-- **El Marraki's $O(x / \log x)$ explicit Mertens bound.** Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`M`) and
$\rho(v) = \psi(v) - \lfloor v \rfloor$ (`rho`). Assuming $|M(u)| \le u / 4345$ for
$u \ge 2160535$, $|M(u)| \le 0.10917\, u / \log u$ for $685 \le u < 2160535$,
$|\rho(v)| \le 0.00776291\, v / \log v$ for $v > e^{22}$, and
$|\rho(v)| \le 8.072\, v / (\log v)^2$ for $v > 1$, we have
$|M(x)| \le 0.10917\, x / \log x$ for every real $x \ge 685$.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Theorem 2. -/
public theorem el_marraki_thm2
    (hM0 : ∀ u, 2160535 ≤ u → |M u| ≤ u / 4345)
    (hM_mid : ∀ u, 685 ≤ u → u < 2160535 → |M u| ≤ 0.10917 * u / Real.log u)
    (hρ1 : ∀ v, Real.exp 22 < v → |rho v| ≤ 0.00776291 * v / Real.log v)
    (hρ2 : ∀ v, 1 < v → |rho v| ≤ 8.072 * v / (Real.log v) ^ 2) :
    ∀ x, 685 ≤ x → |M x| ≤ 0.10917 * x / Real.log x := by
  have hM1 := el_marraki_step1 hM0 hρ1
  have hρ2' : ∀ v, (2 : ℝ) ≤ v → |rho v| ≤ 8.072 * v / (Real.log v) ^ (2 : ℝ) := by
    intro v hv; rw [Real.rpow_two]; exact hρ2 v (by linarith)
  have hT_lo : (36.7695 : ℝ) ≤ (1352 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 1352) (c := 36.7695) (e := ((2 - 1 / 2 : ℝ) / (2 + 1))) (p :=
      1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_hi : (1352 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) ≤ 36.7696 := by
    exact rpow_le_of_le_pow_eq (x := 1352) (c := 36.7696) (e := ((2 - 1 / 2 : ℝ) / (2 + 1))) (p :=
      1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_lo : (34.8826 : ℝ) ≤ (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 1216.8) (c := 34.8826) (e :=
      ((2 - 1 / 2 : ℝ) / (2 + 1))) (p := 1) (q :=
        2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_hi : (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) ≤ 34.8827 := by
    exact rpow_le_of_le_pow_eq (x := 1216.8) (c := 34.8827) (e :=
      ((2 - 1 / 2 : ℝ) / (2 + 1))) (p := 1) (q :=
        2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlogD : (0.91 : ℝ) < Real.log 11.823 := by
    have := log_ge_sub_div (by norm_num : (1 : ℝ) ≤ 11.823); linarith
  have hpi2 := pi_sq_gt
  have hBpi : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * (11.823 : ℝ) ^ (2 : ℝ)) < 0.035116 := by
    rw [Real.rpow_two]
    have hd : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * 11.823 ^ 2) < 6 * 8.072 / (9.8696 * 11.823 ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hqT_ub : (11.823 : ℝ) / (1352 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) ≤ 0.32155 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11.823) (by norm_num) hT_lo
    linarith
  have hqT_lb : (0.32154 : ℝ) ≤ (11.823 : ℝ) / (1352 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11.823) (by positivity) hT_hi
    linarith
  have hq0_ub : (11.823 : ℝ) / (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) ≤ 0.33894 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11.823) (by norm_num) hT0_lo
    linarith
  have hq0_lb : (0.33893 : ℝ) ≤ (11.823 : ℝ) / (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11.823) (by positivity) hT0_hi
    linarith
  have homT : (0.82368 : ℝ) ≤
    (1 - 11.823 / (1352 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1))) ^ (1 / 2 : ℝ) := by
    have h1 : (0.82368 : ℝ) ≤ (1 - 0.32155 : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.32155) (c := 0.82368) (p := 1) (q := 2) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hom0 : (0.81305 : ℝ) ≤
    (1 - 11.823 / (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1))) ^ (1 / 2 : ℝ) := by
    have h1 : (0.81305 : ℝ) ≤ (1 - 0.33894 : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.33894) (c := 0.81305) (p := 1) (q := 2) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hF0 : elMarrakiF 0.002969 8.072 (1 / 2) 2 11.823 0 ≤ 0.10906 := by
    simp only [elMarrakiF, sub_zero, Real.one_rpow, div_one, mul_one]; linarith
  have hFT : elMarrakiF 0.002969 8.072 (1 / 2) 2 11.823
      (11.823 / (1352 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1))) ≤ 0.10906 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 0.002969 * 11.823)
      (by norm_num) homT
    have hm2 : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * (11.823 : ℝ) ^ (2 : ℝ)) *
        (1 - 11.823 / (1352 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1))) ≤ 0.035116 * (1 - 0.32154) :=
      mul_le_mul hBpi.le (by linarith) (by linarith) (by norm_num)
    linarith
  have hFT0 : elMarrakiF 0.002969 8.072 (1 / 2) 2 11.823
      (11.823 / (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1))) ≤ 0.1096 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 0.002969 * 11.823)
      (by norm_num) hom0
    have hm2 : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * (11.823 : ℝ) ^ (2 : ℝ)) *
        (1 - 11.823 / (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1))) ≤ 0.035116 * (1 - 0.33893) :=
      mul_le_mul hBpi.le (by linarith) (by linarith) (by norm_num)
    linarith
  have hexp135 : (1e20 : ℝ) ≤ Real.exp (1352 - 1216.8) :=
    exp_ge_of_pow_le (n := 51) (by norm_num) (by norm_num)
  have hstep := el_marraki_step (α := 1 / 2) (β := 2) (A := 0.002969) (B := 8.072) (D := 11.823)
    (u0 := 2160535) (v0 := 2) (T0 := 1216.8) (T := 1352)
    (K_C := 1) (eps0_ub := 0.1096) (eps_ub := 0.10906) (target := 0.10917)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hM1 hρ2'
    (by linarith [Real.exp_one_lt_d9]) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using abs_M_le_self (Real.exp_pos 1216.8).le)
    (by
      rw [Real.rpow_two]
      have hm1 : (0.002969 : ℝ) * 11.823 ^ 2 * 0.91 ≤ 0.002969 * 11.823 ^ 2 * Real.log 11.823 := by
        nlinarith
      have hm2 := mul_le_mul hm1 hT0_lo (by norm_num) (by positivity)
      linarith)
    (by linarith) hF0 hFT hFT0
    (by
      have heq : ((1 / 2 + 1 : ℝ) / (2 + 1)) = (2 - 1 / 2 : ℝ) / (2 + 1) := by norm_num
      rw [heq]; linarith)
    (by
      have heq : ((1 / 2 + 1 : ℝ) / (2 + 1)) = (2 - 1 / 2 : ℝ) / (2 + 1) := by norm_num
      rw [heq]
      exact exp_ge_of_pow_le (n := 2) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 16) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 16) (by linarith) (by norm_num))
    (by
      have h1 : (1 : ℝ) ≤
        ((1 - 11.823 / (1216.8 : ℝ) ^ ((2 - 1 / 2 : ℝ) / (2 + 1))) * 1216.8) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      linarith)
    (by
      rw [Real.rpow_two]
      have he := exp_ge_of_pow_le (t := 1216.8) (n := 22) (c := 1e8) (by norm_num) (by norm_num)
      linarith)
    (by
      have hex1 : ((1 / 2 + 1 : ℝ) * 2 / (2 + 1)) = 1 := by norm_num
      have hex2 : ((1 / 2 + 1 : ℝ) * 2 / (2 + 1) + 1) = 2 := by norm_num
      rw [hex2, hex1, Real.rpow_one, Real.rpow_two, Real.rpow_two]
      have he10 : (1e20 : ℝ) ≤ Real.exp (1352 / 10) := by
        have : (1352 : ℝ) / 10 = 1352 - 1216.8 := by norm_num
        rwa [this]
      have h1 : (1 + 0.1096 / 1216.8) * (1352 / Real.exp (1352 - 1216.8)) ≤ 1e-10 := by
        have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1352) (by norm_num) hexp135
        nlinarith
      have h2 : 0.1096 * 1352 / (1216.8 ^ 2 * Real.exp (1352 / 10)) ≤ 1e-10 := by
        have hd : 0.1096 * 1352 / (1216.8 ^ 2 * Real.exp (1352 / 10)) ≤
          0.1096 * 1352 / (1216.8 ^ 2 * 1e20) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left he10
            (by positivity))
        exact le_trans hd (by norm_num)
      linarith)
  have hstep' : ∀ x, Real.exp 1352 ≤ x → |M x| ≤ 0.10917 * x / (Real.log x) ^ (1 : ℝ) := by
    have he : ((1 / 2 + 1 : ℝ) * 2 / (2 + 1)) = 1 := by norm_num
    intro x hx; rw [← he]; exact hstep x hx
  have hlarge : ∀ x, 2160535 ≤ x → |M x| ≤ 0.10917 * x / (Real.log x) ^ (1 : ℝ) :=
    el_marraki_stitch (α := 1 / 2) (γ := 1) (A := 0.002969) (C := 0.10917)
      (u0 := 2160535) (T := 1352) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by
        have heq : (1 : ℝ) - 1 / 2 = (2 - 1 / 2 : ℝ) / (2 + 1) := by norm_num
        rw [heq]; linarith)
      hM1 hstep'
  intro x hx
  by_cases hbig : 2160535 ≤ x
  · simpa [Real.rpow_one] using hlarge x hbig
  · push Not at hbig
    exact hM_mid x hx hbig

set_option maxHeartbeats 400000 in
-- Multi-stage explicit numerical interval verification.
/-- **Step 3 (`α = 1 → 4/3`):** `|M(x)| ≤ 1.3640 x / (log x)^{4/3}` for all `x ≥ 685`. -/
private theorem el_marraki_step3
    (hM2 : ∀ u, 685 ≤ u → |M u| ≤ 0.10917 * u / Real.log u)
    (hρ2 : ∀ v, 1 < v → |rho v| ≤ 8.072 * v / (Real.log v) ^ 2) :
    ∀ x, 685 ≤ x → |M x| ≤ 1.364 * x / (Real.log x) ^ (4 / 3 : ℝ) := by
  have hM2' : ∀ u, (685 : ℝ) ≤ u → |M u| ≤ 0.10917 * u / (Real.log u) ^ (1 : ℝ) := by
    intro u hu; rw [Real.rpow_one]; exact hM2 u hu
  have hρ2' : ∀ v, (2 : ℝ) ≤ v → |rho v| ≤ 8.072 * v / (Real.log v) ^ (2 : ℝ) := by
    intro v hv; rw [Real.rpow_two]; exact hρ2 v (by linarith)
  have hT_lo : (12.4933 : ℝ) ≤ (1950 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 1950) (c := 12.4933) (e := ((2 - 1 : ℝ) / (2 + 1))) (p :=
      1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_hi : (1950 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) ≤ 12.4934 := by
    exact rpow_le_of_le_pow_eq (x := 1950) (c := 12.4934) (e := ((2 - 1 : ℝ) / (2 + 1))) (p :=
      1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_lo : (12.0621 : ℝ) ≤ (1755 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 1755) (c := 12.0621) (e := ((2 - 1 : ℝ) / (2 + 1))) (p :=
      1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_hi : (1755 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) ≤ 12.0622 := by
    exact rpow_le_of_le_pow_eq (x := 1755) (c := 12.0622) (e := ((2 - 1 : ℝ) / (2 + 1))) (p :=
      1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlogD : (0.71 : ℝ) < Real.log 3.556 := by
    have := log_ge_sub_div (by norm_num : (1 : ℝ) ≤ 3.556); linarith
  have hpi2 := pi_sq_gt
  have hBpi : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * (3.556 : ℝ) ^ (2 : ℝ)) < 0.388101 := by
    rw [Real.rpow_two]
    have hd : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * 3.556 ^ 2) < 6 * 8.072 / (9.8696 * 3.556 ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hqT_ub : (3.556 : ℝ) / (1950 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) ≤ 0.28464 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3.556) (by norm_num) hT_lo
    linarith
  have hqT_lb : (0.28463 : ℝ) ≤ (3.556 : ℝ) / (1950 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3.556) (by positivity) hT_hi
    linarith
  have hq0_ub : (3.556 : ℝ) / (1755 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) ≤ 0.29481 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3.556) (by norm_num) hT0_lo
    linarith
  have hq0_lb : (0.29480 : ℝ) ≤ (3.556 : ℝ) / (1755 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3.556) (by positivity) hT0_hi
    linarith
  have hF0 : elMarrakiF 0.10917 8.072 1 2 3.556 0 ≤ 1.363 := by
    simp only [elMarrakiF, sub_zero, Real.one_rpow, div_one, mul_one]; linarith
  have hFT : elMarrakiF 0.10917 8.072 1 2 3.556
      (3.556 / (1950 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1))) ≤ 1.363 := by
    simp only [elMarrakiF, Real.rpow_one]
    have hd1 : 2 * 0.10917 * 3.556 / (1 - 3.556 / (1950 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1))) ≤
        2 * 0.10917 * 3.556 / (1 - 0.28464) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 3.556 / (1950 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) ≤
        1 - 0.28463)
      (by linarith) (by norm_num)
    linarith
  have hFT0 : elMarrakiF 0.10917 8.072 1 2 3.556
      (3.556 / (1755 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1))) ≤ 1.375 := by
    simp only [elMarrakiF, Real.rpow_one]
    have hd1 : 2 * 0.10917 * 3.556 / (1 - 3.556 / (1755 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1))) ≤
        2 * 0.10917 * 3.556 / (1 - 0.29481) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 3.556 / (1755 : ℝ) ^ ((2 - 1 : ℝ) / (2 + 1)) ≤
        1 - 0.29480)
      (by linarith) (by norm_num)
    linarith
  have h09_lo : (0.782 : ℝ) ≤ (0.9 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1) + 1) := by
    exact rpow_ge_of_pow_le_eq (x := 0.9) (c := 0.782) (e := ((1 + 1 : ℝ) * 2 / (2 + 1) + 1)) (p :=
      7) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hexp195 : (1e25 : ℝ) ≤ Real.exp (1950 - 1755) :=
    exp_ge_of_pow_le (n := 64) (by norm_num) (by norm_num)
  have hT_pow43 : (1950 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1)) ≤ 25000 := by
    exact rpow_le_of_le_pow_eq (x := 1950) (c := 25000) (e := ((1 + 1 : ℝ) * 2 / (2 + 1))) (p :=
      4) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstep := el_marraki_step (α := 1) (β := 2) (A := 0.10917) (B := 8.072) (D := 3.556)
    (u0 := 685) (v0 := 2) (T0 := 1755) (T := 1950)
    (K_C := 1) (eps0_ub := 1.375) (eps_ub := 1.363) (target := 1.364)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hM2' hρ2'
    (by linarith [Real.exp_one_lt_d9]) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using abs_M_le_self (Real.exp_pos 1755).le)
    (by
      rw [Real.rpow_two]
      have hm1 : (0.10917 : ℝ) * 3.556 ^ 2 * 0.71 ≤ 0.10917 * 3.556 ^ 2 * Real.log 3.556 := by
        nlinarith
      have hm2 := mul_le_mul hm1 hT0_lo (by norm_num) (by positivity)
      linarith)
    (by linarith) hF0 hFT hFT0
    (by
      have h1 : (10 : ℝ) ≤ (1755 : ℝ) ^ ((1 + 1 : ℝ) / (2 + 1)) := by
        exact rpow_ge_of_pow_le_eq (x := 1755) (c := 10) (e := ((1 + 1 : ℝ) / (2 + 1))) (p :=
          2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith)
    (by
      have h1 : (10 : ℝ) ≤ (1755 : ℝ) ^ ((1 + 1 : ℝ) / (2 + 1)) := by
        exact rpow_ge_of_pow_le_eq (x := 1755) (c := 10) (e := ((1 + 1 : ℝ) / (2 + 1))) (p :=
          2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact exp_ge_of_pow_le (n := 2) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by rw [Real.rpow_one]; linarith)
    (by
      rw [Real.rpow_two]
      have he := exp_ge_of_pow_le (t := 1755) (n := 22) (c := 1e8) (by norm_num) (by norm_num)
      linarith)
    (by
      have hT0_ge1 : (1 : ℝ) ≤ (1755 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1)) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hT0_ge1' : (1 : ℝ) ≤ (1755 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1) + 1) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have he10 : (1e25 : ℝ) ≤ Real.exp (1950 / 10) := by
        have h : (1950 : ℝ) / 10 = 1950 - 1755 := by norm_num
        rwa [h]
      have h1 : (1 + 1.375 / (1755 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1))) *
          ((1950 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1)) / Real.exp (1950 - 1755)) ≤ 1e-10 := by
        have ha : (1.375 : ℝ) / (1755 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1)) ≤ 1.375 :=
          div_le_self (by norm_num) hT0_ge1
        have hb : (1950 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1)) / Real.exp (1950 - 1755) ≤
          25000 / 1e25 :=
          div_le_div₀ (by norm_num) hT_pow43 (by norm_num) hexp195
        have hm := mul_le_mul (by linarith : 1 + 1.375 / (1755 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 +
          1)) ≤ 2.375)
          hb (by positivity) (by norm_num)
        linarith
      have h2 : 1.375 * (1950 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1)) /
          ((1755 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1) + 1) * Real.exp (1950 / 10)) ≤ 1e-10 := by
        have hden : (1 : ℝ) * 1e25 ≤
          (1755 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1) + 1) * Real.exp (1950 / 10) :=
          mul_le_mul hT0_ge1' he10 (by norm_num) (by positivity)
        have hd := div_le_div₀ (by norm_num) (by nlinarith : 1.375 * (1950 : ℝ) ^ ((1 +
          1 : ℝ) * 2 / (2 + 1)) ≤ 1.375 * 25000)
          (by norm_num) hden
        linarith
      have h3 : (1.375 : ℝ) / (1950 * (0.9 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1) + 1)) ≤ 0.00091 := by
        have hd : (1.375 : ℝ) / (1950 * (0.9 : ℝ) ^ ((1 + 1 : ℝ) * 2 / (2 + 1) + 1)) ≤
          1.375 / (1950 * 0.782) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        linarith
      linarith)
  have hstep' : ∀ x, Real.exp 1950 ≤ x → |M x| ≤ 1.364 * x / (Real.log x) ^ (4 / 3 : ℝ) := by
    have he : ((1 + 1 : ℝ) * 2 / (2 + 1)) = 4 / 3 := by norm_num
    intro x hx; rw [← he]; exact hstep x hx
  exact el_marraki_stitch (α := 1) (γ := 4 / 3) (A := 0.10917) (C := 1.364)
    (u0 := 685) (T := 1950) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have heq : (4 / 3 : ℝ) - 1 = (2 - 1 : ℝ) / (2 + 1) := by norm_num
      rw [heq]; linarith)
    hM2' hstep'

set_option maxHeartbeats 400000 in
-- Multi-stage explicit numerical interval verification.
/-- **Step 4 (`α = 4/3 → 14/9`):** `|M(x)| ≤ 7.8538 x / (log x)^{14/9}` for all `x ≥ 685`. -/
private theorem el_marraki_step4
    (hM3 : ∀ u, 685 ≤ u → |M u| ≤ 1.364 * u / (Real.log u) ^ (4 / 3 : ℝ))
    (hρ2 : ∀ v, 1 < v → |rho v| ≤ 8.072 * v / (Real.log v) ^ 2) :
    ∀ x, 685 ≤ x → |M x| ≤ 7.8538 * x / (Real.log x) ^ (14 / 9 : ℝ) := by
  have hρ2' : ∀ v, (2 : ℝ) ≤ v → |rho v| ≤ 8.072 * v / (Real.log v) ^ (2 : ℝ) := by
    intro v hv; rw [Real.rpow_two]; exact hρ2 v (by linarith)
  have hT_lo : (5.757 : ℝ) ≤ (2637 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 2637) (c := 5.757) (e := ((2 - 4 / 3 : ℝ) / (2 + 1))) (p :=
      2) (q := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_hi : (2637 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) ≤ 5.7578 := by
    exact rpow_le_of_le_pow_eq (x := 2637) (c := 5.7578) (e := ((2 - 4 / 3 : ℝ) / (2 + 1))) (p :=
      2) (q := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_lo : (5.624 : ℝ) ≤ (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 2373.3) (c := 5.624) (e := ((2 - 4 / 3 : ℝ) / (2 + 1))) (p :=
      2) (q := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_hi : (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) ≤ 5.625 := by
    exact rpow_le_of_le_pow_eq (x := 2373.3) (c := 5.625) (e := ((2 - 4 / 3 : ℝ) / (2 + 1))) (p :=
      2) (q := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- `log 1.532 > 0.426` via `1.532 > exp(0.426)` or `log(1.532) ≥ 2*(0.532)/(2.532) = 0.4202`!
  have hlogD : (0.42 : ℝ) < Real.log 1.532 := by
    -- `exp(0.42) < 1.522 < 1.532`
    have hb := Real.exp_bound (x := (0.42 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, zero_add] at hb
    rw [abs_le] at hb; norm_num at hb
    exact log_gt_of_exp_lt (by norm_num) (by linarith)
  have hpi2 := pi_sq_gt
  have hBpi : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * (1.532 : ℝ) ^ (2 : ℝ)) < 2.0909 := by
    rw [Real.rpow_two]
    have hd : 6 * (8.072 : ℝ) / (Real.pi ^ 2 * 1.532 ^ 2) < 6 * 8.072 / (9.8696 * 1.532 ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    exact lt_trans hd (by norm_num)
  have hqT_ub : (1.532 : ℝ) / (2637 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) ≤ 0.26612 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.532) (by norm_num) hT_lo
    linarith
  have hqT_lb : (0.26606 : ℝ) ≤ (1.532 : ℝ) / (2637 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.532) (by positivity) hT_hi
    linarith
  have hq0_ub : (1.532 : ℝ) / (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) ≤ 0.27241 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.532) (by norm_num) hT0_lo
    linarith
  have hq0_lb : (0.27235 : ℝ) ≤ (1.532 : ℝ) / (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.532) (by positivity) hT0_hi
    linarith
  have homT : (0.6619 : ℝ) ≤
    (1 - 1.532 / (2637 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1))) ^ (4 / 3 : ℝ) := by
    have h1 : (0.6619 : ℝ) ≤ (1 - 0.26612 : ℝ) ^ (4 / 3 : ℝ) := by
      simpa [show (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.26612) (c := 0.6619) (p := 4) (q := 3) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hom0 : (0.6544 : ℝ) ≤
    (1 - 1.532 / (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1))) ^ (4 / 3 : ℝ) := by
    have h1 : (0.6544 : ℝ) ≤ (1 - 0.27241 : ℝ) ^ (4 / 3 : ℝ) := by
      simpa [show (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.27241) (c := 0.6544) (p := 4) (q := 3) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hF0 : elMarrakiF 1.364 8.072 (4 / 3) 2 1.532 0 ≤ 7.849 := by
    simp only [elMarrakiF, sub_zero, Real.one_rpow, div_one, mul_one]; linarith
  have hFT : elMarrakiF 1.364 8.072 (4 / 3) 2 1.532
      (1.532 / (2637 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1))) ≤ 7.849 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 1.364 * 1.532)
      (by norm_num) homT
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 1.532 / (2637 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) ≤
        1 - 0.26606)
      (by linarith) (by norm_num)
    linarith
  have hFT0 : elMarrakiF 1.364 8.072 (4 / 3) 2 1.532
      (1.532 / (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1))) ≤ 7.909 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 1.364 * 1.532)
      (by norm_num) hom0
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 1.532 / (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1)) ≤
        1 - 0.27235)
      (by linarith) (by norm_num)
    linarith
  have h09_lo : (0.763 : ℝ) ≤ (0.9 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1) + 1) := by
    exact rpow_ge_of_pow_le_eq (x := 0.9) (c := 0.763) (e :=
      ((4 / 3 + 1 : ℝ) * 2 / (2 + 1) + 1)) (p := 23) (q :=
        9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hexp263 : (1e25 : ℝ) ≤ Real.exp (2637 - 2373.3) :=
    exp_ge_of_pow_le (n := 64) (by norm_num) (by norm_num)
  have hT_pow149 : (2637 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1)) ≤ 1e6 := by
    exact rpow_le_of_le_pow_eq (x := 2637) (c := 1e6) (e := ((4 / 3 + 1 : ℝ) * 2 / (2 + 1))) (p :=
      14) (q := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstep := el_marraki_step (α := 4 / 3) (β := 2) (A := 1.364) (B := 8.072) (D := 1.532)
    (u0 := 685) (v0 := 2) (T0 := 2373.3) (T := 2637)
    (K_C := 1) (eps0_ub := 7.909) (eps_ub := 7.849) (target := 7.8538)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hM3 hρ2'
    (by linarith [Real.exp_one_lt_d9]) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using abs_M_le_self (Real.exp_pos 2373.3).le)
    (by
      rw [Real.rpow_two]
      have hm1 : (1.364 : ℝ) * 1.532 ^ 2 * 0.42 ≤ 1.364 * 1.532 ^ 2 * Real.log 1.532 := by nlinarith
      have hm2 := mul_le_mul hm1 hT0_lo (by norm_num) (by positivity)
      linarith)
    (by linarith) hF0 hFT hFT0
    (by
      have h1 : (20 : ℝ) ≤ (2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) / (2 + 1)) := by
        exact rpow_ge_of_pow_le_eq (x := 2373.3) (c := 20) (e := ((4 / 3 + 1 : ℝ) / (2 + 1))) (p :=
          7) (q := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith)
    (by
      have h1 : (20 : ℝ) ≤ (2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) / (2 + 1)) := by
        exact rpow_ge_of_pow_le_eq (x := 2373.3) (c := 20) (e := ((4 / 3 + 1 : ℝ) / (2 + 1))) (p :=
          7) (q := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact exp_ge_of_pow_le (n := 2) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by
      have h1 : (10 : ℝ) ≤
        ((1 - 1.532 / (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1))) * 2373.3) ^ (4 / 3 : ℝ) := by
        have hbase : (10 : ℝ) ≤
          (1 - 1.532 / (2373.3 : ℝ) ^ ((2 - 4 / 3 : ℝ) / (2 + 1))) * 2373.3 := by linarith
        have hpow : (10 : ℝ) ^ (1 : ℝ) ≤ (10 : ℝ) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at hpow
        exact le_trans hpow (Real.rpow_le_rpow (by norm_num) hbase (by norm_num))
      linarith)
    (by
      rw [Real.rpow_two]
      have he := exp_ge_of_pow_le (t := 2373.3) (n := 22) (c := 1e8) (by norm_num) (by norm_num)
      linarith)
    (by
      have hT0_ge1 : (1 : ℝ) ≤ (2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1)) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hT0_ge1' : (1 : ℝ) ≤ (2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1) + 1) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have he10 : (1e25 : ℝ) ≤ Real.exp (2637 / 10) := by
        have h : (2637 : ℝ) / 10 = 2637 - 2373.3 := by norm_num
        rwa [h]
      have h1 : (1 + 7.909 / (2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1))) *
          ((2637 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1)) / Real.exp (2637 - 2373.3)) ≤ 1e-10 := by
        have ha : (7.909 : ℝ) / (2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1)) ≤ 7.909 :=
          div_le_self (by norm_num) hT0_ge1
        have hb : (2637 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1)) / Real.exp (2637 - 2373.3) ≤
          1e6 / 1e25 :=
          div_le_div₀ (by norm_num) hT_pow149 (by norm_num) hexp263
        have hm := mul_le_mul (by linarith : 1 + 7.909 / (2373.3 : ℝ) ^ ((4 / 3 +
          1 : ℝ) * 2 / (2 + 1)) ≤ 8.909)
          hb (by positivity) (by norm_num)
        linarith
      have h2 : 7.909 * (2637 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1)) /
          ((2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1) + 1) * Real.exp (2637 / 10)) ≤ 1e-10 := by
        have hden : (1 : ℝ) * 1e25 ≤
          (2373.3 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1) + 1) * Real.exp (2637 / 10) :=
          mul_le_mul hT0_ge1' he10 (by norm_num) (by positivity)
        have hd := div_le_div₀ (by norm_num) (by nlinarith : 7.909 * (2637 : ℝ) ^ ((4 / 3 +
          1 : ℝ) * 2 / (2 + 1)) ≤ 7.909 * 1e6)
          (by norm_num) hden
        linarith
      have h3 : (7.909 : ℝ) / (2637 * (0.9 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1) + 1)) ≤ 0.004 := by
        have hd : (7.909 : ℝ) / (2637 * (0.9 : ℝ) ^ ((4 / 3 + 1 : ℝ) * 2 / (2 + 1) + 1)) ≤
          7.909 / (2637 * 0.763) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        linarith
      linarith)
  have hstep' : ∀ x, Real.exp 2637 ≤ x → |M x| ≤ 7.8538 * x / (Real.log x) ^ (14 / 9 : ℝ) := by
    have he : ((4 / 3 + 1 : ℝ) * 2 / (2 + 1)) = 14 / 9 := by norm_num
    intro x hx; rw [← he]; exact hstep x hx
  exact el_marraki_stitch (α := 4 / 3) (γ := 14 / 9) (A := 1.364) (C := 7.8538)
    (u0 := 685) (T := 2637) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have heq : (14 / 9 : ℝ) - 4 / 3 = (2 - 4 / 3 : ℝ) / (2 + 1) := by norm_num
      rw [heq]; linarith)
    hM3 hstep'

set_option maxHeartbeats 400000 in
-- Multi-stage explicit numerical interval verification.
/-- **Step 5 (`α = 14/9 → 23/12`):** `|M(x)| ≤ 173.9913 x / (log x)^{23/12}` for all `x ≥ 685`. -/
private theorem el_marraki_step5
    (hM4 : ∀ u, 685 ≤ u → |M u| ≤ 7.8538 * u / (Real.log u) ^ (14 / 9 : ℝ))
    (hρ3 : ∀ v, 1 < v → |rho v| ≤ 10644 * v / (Real.log v) ^ 3) :
    ∀ x, 685 ≤ x → |M x| ≤ 173.9913 * x / (Real.log x) ^ (23 / 12 : ℝ) := by
  have hρ3' : ∀ v, (2 : ℝ) ≤ v → |rho v| ≤ 10644 * v / (Real.log v) ^ (3 : ℝ) := by
    intro v hv; norm_cast; exact hρ3 v (by linarith)
  have hT_lo : (22.153 : ℝ) ≤ (5319 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 5319) (c := 22.153) (e := ((3 - 14 / 9 : ℝ) / (3 + 1))) (p :=
      13) (q := 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_hi : (5319 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) ≤ 22.1535 := by
    exact rpow_le_of_le_pow_eq (x := 5319) (c := 22.1535) (e := ((3 - 14 / 9 : ℝ) / (3 + 1))) (p :=
      13) (q := 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_lo : (21.326 : ℝ) ≤ (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 4787.1) (c := 21.326) (e :=
      ((3 - 14 / 9 : ℝ) / (3 + 1))) (p := 13) (q :=
        36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_hi : (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) ≤ 21.327 := by
    exact rpow_le_of_le_pow_eq (x := 4787.1) (c := 21.327) (e :=
      ((3 - 14 / 9 : ℝ) / (3 + 1))) (p := 13) (q :=
        36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlogD : (0.83 : ℝ) < Real.log 5.929 := by
    have := log_ge_sub_div (by norm_num : (1 : ℝ) ≤ 5.929); linarith
  have hpi2 := pi_sq_gt
  have hBpi : 6 * (10644 : ℝ) / (Real.pi ^ 2 * (5.929 : ℝ) ^ (3 : ℝ)) < 31.053 := by
    rw [show (5.929 : ℝ) ^ (3 : ℝ) = (5.929 : ℝ) ^ 3 by norm_cast]
    have hd : 6 * (10644 : ℝ) / (Real.pi ^ 2 * 5.929 ^ 3) < 6 * 10644 / (9.8696 * 5.929 ^ 3) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hqT_ub : (5.929 : ℝ) / (5319 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) ≤ 0.26764 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.929) (by norm_num) hT_lo
    linarith
  have hqT_lb : (0.26762 : ℝ) ≤ (5.929 : ℝ) / (5319 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.929) (by positivity) hT_hi
    linarith
  have hq0_ub : (5.929 : ℝ) / (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) ≤ 0.27802 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.929) (by norm_num) hT0_lo
    linarith
  have hq0_lb : (0.27800 : ℝ) ≤ (5.929 : ℝ) / (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.929) (by positivity) hT0_hi
    linarith
  have homT : (0.61597 : ℝ) ≤
    (1 - 5.929 / (5319 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1))) ^ (14 / 9 : ℝ) := by
    have h1 : (0.61597 : ℝ) ≤ (1 - 0.26764 : ℝ) ^ (14 / 9 : ℝ) := by
      simpa [show (14 / 9 : ℝ) = ((14 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.26764) (c := 0.61597) (p := 14) (q := 9) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hom0 : (0.6024 : ℝ) ≤
    (1 - 5.929 / (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1))) ^ (14 / 9 : ℝ) := by
    have h1 : (0.6024 : ℝ) ≤ (1 - 0.27802 : ℝ) ^ (14 / 9 : ℝ) := by
      simpa [show (14 / 9 : ℝ) = ((14 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.27802) (c := 0.6024) (p := 14) (q := 9) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hF0 : elMarrakiF 7.8538 10644 (14 / 9) 3 5.929 0 ≤ 173.94 := by
    simp only [elMarrakiF, sub_zero, Real.one_rpow, div_one, mul_one]; linarith
  have hFT : elMarrakiF 7.8538 10644 (14 / 9) 3 5.929
      (5.929 / (5319 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1))) ≤ 173.94 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 7.8538 * 5.929)
      (by norm_num) homT
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 5.929 / (5319 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) ≤
        1 - 0.26762)
      (by linarith) (by norm_num)
    linarith
  have hFT0 : elMarrakiF 7.8538 10644 (14 / 9) 3 5.929
      (5.929 / (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1))) ≤ 177.05 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 7.8538 * 5.929)
      (by norm_num) hom0
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 5.929 / (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1)) ≤
        1 - 0.27800)
      (by linarith) (by norm_num)
    linarith
  have h09_lo : (0.735 : ℝ) ≤ (0.9 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1) + 1) := by
    exact rpow_ge_of_pow_le_eq (x := 0.9) (c := 0.735) (e :=
      ((14 / 9 + 1 : ℝ) * 3 / (3 + 1) + 1)) (p := 35) (q :=
        12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hexp531 : (1e25 : ℝ) ≤ Real.exp (5319 - 4787.1) :=
    exp_ge_of_pow_le (n := 64) (by norm_num) (by norm_num)
  have hT_pow2312 : (5319 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) ≤ 1e8 := by
    have hle : (5319 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) ≤ (5319 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_two] at hle; linarith
  have hstep := el_marraki_step (α := 14 / 9) (β := 3) (A := 7.8538) (B := 10644) (D := 5.929)
    (u0 := 685) (v0 := 2) (T0 := 4787.1) (T := 5319)
    (K_C := 1) (eps0_ub := 177.05) (eps_ub := 173.94) (target := 173.9913)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hM4 hρ3'
    (by linarith [Real.exp_one_lt_d9]) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using abs_M_le_self (Real.exp_pos 4787.1).le)
    (by
      rw [show (5.929 : ℝ) ^ (3 : ℝ) = (5.929 : ℝ) ^ 3 by norm_cast]
      have hm1 : (7.8538 : ℝ) * 5.929 ^ 3 * 0.83 ≤ 7.8538 * 5.929 ^ 3 * Real.log 5.929 := by
        nlinarith
      have hm2 := mul_le_mul hm1 hT0_lo (by norm_num) (by positivity)
      linarith)
    (by linarith) hF0 hFT hFT0
    (by
      have h1 : (20 : ℝ) ≤ (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) / (3 + 1)) := by
        have hle : (4787.1 : ℝ) ^ (1 / 2 : ℝ) ≤ (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) / (3 + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (20 : ℝ) ≤ (4787.1 : ℝ) ^ (1 / 2 : ℝ) := by
          exact rpow_ge_of_pow_le_eq (x := 4787.1) (c := 20) (e := (1 / 2 : ℝ)) (p := 1) (q :=
            2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith
      linarith)
    (by
      have h1 : (20 : ℝ) ≤ (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) / (3 + 1)) := by
        have hle : (4787.1 : ℝ) ^ (1 / 2 : ℝ) ≤ (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) / (3 + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (20 : ℝ) ≤ (4787.1 : ℝ) ^ (1 / 2 : ℝ) := by
          exact rpow_ge_of_pow_le_eq (x := 4787.1) (c := 20) (e := (1 / 2 : ℝ)) (p := 1) (q :=
            2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith
      exact exp_ge_of_pow_le (n := 2) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by
      have hbase : (100 : ℝ) ≤
        (1 - 5.929 / (4787.1 : ℝ) ^ ((3 - 14 / 9 : ℝ) / (3 + 1))) * 4787.1 := by linarith
      have hpow : (100 : ℝ) ^ (1 : ℝ) ≤ (100 : ℝ) ^ (14 / 9 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at hpow
      have := le_trans hpow (Real.rpow_le_rpow (by norm_num) hbase (by norm_num))
      linarith)
    (by
      rw [show (4787.1 : ℝ) ^ (3 : ℝ) = (4787.1 : ℝ) ^ 3 by norm_cast]
      have he := exp_ge_of_pow_le (t := 4787.1) (n := 31) (c := 1e12) (by norm_num) (by norm_num)
      linarith)
    (by
      have hT0_ge1 : (1 : ℝ) ≤ (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hT0_ge1' : (1 : ℝ) ≤ (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1) + 1) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have he10 : (1e25 : ℝ) ≤ Real.exp (5319 / 10) := by
        have h : (5319 : ℝ) / 10 = 5319 - 4787.1 := by norm_num
        rwa [h]
      have h1 : (1 + 177.05 / (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1))) *
          ((5319 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) / Real.exp (5319 - 4787.1)) ≤ 1e-10 := by
        have ha : (177.05 : ℝ) / (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) ≤ 177.05 :=
          div_le_self (by norm_num) hT0_ge1
        have hb : (5319 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) / Real.exp (5319 - 4787.1) ≤
          1e8 / 1e25 :=
          div_le_div₀ (by norm_num) hT_pow2312 (by norm_num) hexp531
        have hm := mul_le_mul (by linarith : 1 + 177.05 / (4787.1 : ℝ) ^ ((14 / 9 +
          1 : ℝ) * 3 / (3 + 1)) ≤ 178.05)
          hb (by positivity) (by norm_num)
        linarith
      have h2 : 177.05 * (5319 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) /
          ((4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1) + 1) * Real.exp (5319 / 10)) ≤ 1e-10 := by
        have hden : (1 : ℝ) * 1e25 ≤
          (4787.1 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1) + 1) * Real.exp (5319 / 10) :=
          mul_le_mul hT0_ge1' he10 (by norm_num) (by positivity)
        have hd := div_le_div₀ (by norm_num) (by nlinarith : 177.05 * (5319 : ℝ) ^ ((14 / 9 +
          1 : ℝ) * 3 / (3 + 1)) ≤ 177.05 * 1e8)
          (by norm_num) hden
        linarith
      have h3 : (177.05 : ℝ) / (5319 * (0.9 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1) + 1)) ≤ 0.046 :=
        by
        have hd : (177.05 : ℝ) / (5319 * (0.9 : ℝ) ^ ((14 / 9 + 1 : ℝ) * 3 / (3 + 1) + 1)) ≤
          177.05 / (5319 * 0.735) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        linarith
      linarith)
  have hstep' : ∀ x, Real.exp 5319 ≤ x → |M x| ≤ 173.9913 * x / (Real.log x) ^ (23 / 12 : ℝ) := by
    have he : ((14 / 9 + 1 : ℝ) * 3 / (3 + 1)) = 23 / 12 := by norm_num
    intro x hx; rw [← he]; exact hstep x hx
  exact el_marraki_stitch (α := 14 / 9) (γ := 23 / 12) (A := 7.8538) (C := 173.9913)
    (u0 := 685) (T := 5319) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have heq : (23 / 12 : ℝ) - 14 / 9 = (3 - 14 / 9 : ℝ) / (3 + 1) := by norm_num
      rw [heq]; linarith)
    hM4 hstep'

set_option maxHeartbeats 400000 in
-- Multi-stage explicit numerical interval verification.
/-- **Step 6 (`α = 23/12 → 35/16`):** `|M(x)| ≤ 1893.436 x / (log x)^{35/16}` for all `x ≥ exp
6728`. -/
private theorem el_marraki_step6
    (hM5 : ∀ u, 685 ≤ u → |M u| ≤ 173.9913 * u / (Real.log u) ^ (23 / 12 : ℝ))
    (hρ3 : ∀ v, 1 < v → |rho v| ≤ 10644 * v / (Real.log v) ^ 3) :
    ∀ x, Real.exp 6728 ≤ x → |M x| ≤ 1893.436 * x / (Real.log x) ^ (35 / 16 : ℝ) := by
  have hρ3' : ∀ v, (2 : ℝ) ≤ v → |rho v| ≤ 10644 * v / (Real.log v) ^ (3 : ℝ) := by
    intro v hv; norm_cast; exact hρ3 v (by linarith)
  have hT_lo : (10.8822 : ℝ) ≤ (6728 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 6728) (c := 10.8822) (e :=
      ((3 - 23 / 12 : ℝ) / (3 + 1))) (p := 13) (q :=
        48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT_hi : (6728 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) ≤ 10.8823 := by
    exact rpow_le_of_le_pow_eq (x := 6728) (c := 10.8823) (e :=
      ((3 - 23 / 12 : ℝ) / (3 + 1))) (p := 13) (q :=
        48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_lo : (10.5761 : ℝ) ≤ (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) := by
    exact rpow_ge_of_pow_le_eq (x := 6055.2) (c := 10.5761) (e :=
      ((3 - 23 / 12 : ℝ) / (3 + 1))) (p := 13) (q :=
        48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT0_hi : (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) ≤ 10.5762 := by
    exact rpow_le_of_le_pow_eq (x := 6055.2) (c := 10.5762) (e :=
      ((3 - 23 / 12 : ℝ) / (3 + 1))) (p := 13) (q :=
        48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlogD : (0.63 : ℝ) < Real.log 2.733 := by
    have := log_ge_sub_div (by norm_num : (1 : ℝ) ≤ 2.733); linarith
  have hpi2 := pi_sq_gt
  have hBpi : 6 * (10644 : ℝ) / (Real.pi ^ 2 * (2.733 : ℝ) ^ (3 : ℝ)) < 317.0 := by
    rw [show (2.733 : ℝ) ^ (3 : ℝ) = (2.733 : ℝ) ^ 3 by norm_cast]
    have hd : 6 * (10644 : ℝ) / (Real.pi ^ 2 * 2.733 ^ 3) < 6 * 10644 / (9.8696 * 2.733 ^ 3) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
    exact lt_trans hd (by norm_num)
  have hqT_ub : (2.733 : ℝ) / (6728 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) ≤ 0.25115 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.733) (by norm_num) hT_lo
    linarith
  have hqT_lb : (0.25114 : ℝ) ≤ (2.733 : ℝ) / (6728 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.733) (by positivity) hT_hi
    linarith
  have hq0_ub : (2.733 : ℝ) / (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) ≤ 0.25842 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.733) (by norm_num) hT0_lo
    linarith
  have hq0_lb : (0.25841 : ℝ) ≤ (2.733 : ℝ) / (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.733) (by positivity) hT0_hi
    linarith
  have homT : (0.57445 : ℝ) ≤
    (1 - 2.733 / (6728 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1))) ^ (23 / 12 : ℝ) := by
    have h1 : (0.57445 : ℝ) ≤ (1 - 0.25115 : ℝ) ^ (23 / 12 : ℝ) := by
      simpa [show (23 / 12 : ℝ) = ((23 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.25115) (c := 0.57445) (p := 23) (q := 12) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hom0 : (0.56381 : ℝ) ≤
    (1 - 2.733 / (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1))) ^ (23 / 12 : ℝ) := by
    have h1 : (0.56381 : ℝ) ≤ (1 - 0.25842 : ℝ) ^ (23 / 12 : ℝ) := by
      simpa [show (23 / 12 : ℝ) = ((23 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) by norm_num] using
        rpow_ge_of_pow_le (x := 1 - 0.25842) (c := 0.56381) (p := 23) (q := 12) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hF0 : elMarrakiF 173.9913 10644 (23 / 12) 3 2.733 0 ≤ 1893.0 := by
    simp only [elMarrakiF, sub_zero, Real.one_rpow, div_one, mul_one]; linarith
  have hFT : elMarrakiF 173.9913 10644 (23 / 12) 3 2.733
      (2.733 / (6728 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1))) ≤ 1893.0 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 173.9913 * 2.733)
      (by norm_num) homT
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 2.733 / (6728 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) ≤
        1 - 0.25114)
      (by linarith) (by norm_num)
    linarith
  have hFT0 : elMarrakiF 173.9913 10644 (23 / 12) 3 2.733
      (2.733 / (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1))) ≤ 1922.0 := by
    simp only [elMarrakiF]
    have hd1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 173.9913 * 2.733)
      (by norm_num) hom0
    have hm2 :=
      mul_le_mul hBpi.le (by linarith : 1 - 2.733 / (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1)) ≤
        1 - 0.25841)
      (by linarith) (by norm_num)
    linarith
  have h09_lo : (0.714 : ℝ) ≤ (0.9 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1) + 1) := by
    exact rpow_ge_of_pow_le_eq (x := 0.9) (c := 0.714) (e :=
      ((23 / 12 + 1 : ℝ) * 3 / (3 + 1) + 1)) (p := 51) (q :=
        16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hexp672 : (1e25 : ℝ) ≤ Real.exp (6728 - 6055.2) :=
    exp_ge_of_pow_le (n := 64) (by norm_num) (by norm_num)
  have hT_pow3516 : (6728 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) ≤ 1e12 := by
    have hle : (6728 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) ≤ (6728 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [show (6728 : ℝ) ^ (3 : ℝ) = (6728 : ℝ) ^ 3 by norm_cast] at hle; linarith
  have hstep := el_marraki_step (α := 23 / 12) (β := 3) (A := 173.9913) (B := 10644) (D := 2.733)
    (u0 := 685) (v0 := 2) (T0 := 6055.2) (T := 6728)
    (K_C := 1) (eps0_ub := 1922.0) (eps_ub := 1893.0) (target := 1893.436)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hM5 hρ3'
    (by linarith [Real.exp_one_lt_d9]) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using abs_M_le_self (Real.exp_pos 6055.2).le)
    (by
      rw [show (2.733 : ℝ) ^ (3 : ℝ) = (2.733 : ℝ) ^ 3 by norm_cast]
      have hm1 : (173.9913 : ℝ) * 2.733 ^ 3 * 0.63 ≤ 173.9913 * 2.733 ^ 3 * Real.log 2.733 := by
        nlinarith
      have hm2 := mul_le_mul hm1 hT0_lo (by norm_num) (by positivity)
      linarith)
    (by linarith) hF0 hFT hFT0
    (by
      have h1 : (20 : ℝ) ≤ (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) / (3 + 1)) := by
        have hle : (6055.2 : ℝ) ^ (1 / 2 : ℝ) ≤ (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) / (3 + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (20 : ℝ) ≤ (6055.2 : ℝ) ^ (1 / 2 : ℝ) := by
          exact rpow_ge_of_pow_le_eq (x := 6055.2) (c := 20) (e := (1 / 2 : ℝ)) (p := 1) (q :=
            2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith
      linarith)
    (by
      have h1 : (20 : ℝ) ≤ (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) / (3 + 1)) := by
        have hle : (6055.2 : ℝ) ^ (1 / 2 : ℝ) ≤ (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) / (3 + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (20 : ℝ) ≤ (6055.2 : ℝ) ^ (1 / 2 : ℝ) := by
          exact rpow_ge_of_pow_le_eq (x := 6055.2) (c := 20) (e := (1 / 2 : ℝ)) (p := 1) (q :=
            2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith
      exact exp_ge_of_pow_le (n := 2) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by exact exp_ge_of_pow_le (n := 10) (by linarith) (by norm_num))
    (by
      have hbase : (1000 : ℝ) ≤
        (1 - 2.733 / (6055.2 : ℝ) ^ ((3 - 23 / 12 : ℝ) / (3 + 1))) * 6055.2 := by linarith
      have hpow : (1000 : ℝ) ^ (1 : ℝ) ≤ (1000 : ℝ) ^ (23 / 12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at hpow
      have := le_trans hpow (Real.rpow_le_rpow (by norm_num) hbase (by norm_num))
      linarith)
    (by
      rw [show (6055.2 : ℝ) ^ (3 : ℝ) = (6055.2 : ℝ) ^ 3 by norm_cast]
      have he := exp_ge_of_pow_le (t := 6055.2) (n := 31) (c := 1e12) (by norm_num) (by norm_num)
      linarith)
    (by
      have hT0_ge1 : (1 : ℝ) ≤ (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hT0_ge1' : (1 : ℝ) ≤ (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1) + 1) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have he10 : (1e25 : ℝ) ≤ Real.exp (6728 / 10) := by
        have h : (6728 : ℝ) / 10 = 6728 - 6055.2 := by norm_num
        rwa [h]
      have h1 : (1 + 1922.0 / (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1))) *
          ((6728 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) / Real.exp (6728 - 6055.2)) ≤ 1e-6 := by
        have ha : (1922.0 : ℝ) / (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) ≤ 1922.0 :=
          div_le_self (by norm_num) hT0_ge1
        have hb : (6728 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) / Real.exp (6728 - 6055.2) ≤
          1e12 / 1e25 :=
          div_le_div₀ (by norm_num) hT_pow3516 (by norm_num) hexp672
        have hm := mul_le_mul (by linarith : 1 + 1922.0 / (6055.2 : ℝ) ^ ((23 / 12 +
          1 : ℝ) * 3 / (3 + 1)) ≤ 1923.0)
          hb (by positivity) (by norm_num)
        linarith
      have h2 : 1922.0 * (6728 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) /
          ((6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1) + 1) * Real.exp (6728 / 10)) ≤ 1e-6 := by
        have hden : (1 : ℝ) * 1e25 ≤
          (6055.2 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1) + 1) * Real.exp (6728 / 10) :=
          mul_le_mul hT0_ge1' he10 (by norm_num) (by positivity)
        have hd := div_le_div₀ (by norm_num) (by nlinarith : 1922.0 * (6728 : ℝ) ^ ((23 / 12 +
          1 : ℝ) * 3 / (3 + 1)) ≤ 1922.0 * 1e12)
          (by norm_num) hden
        linarith
      have h3 : (1922.0 : ℝ) / (6728 * (0.9 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1) + 1)) ≤
        0.401 := by
        have hd : (1922.0 : ℝ) / (6728 * (0.9 : ℝ) ^ ((23 / 12 + 1 : ℝ) * 3 / (3 + 1) + 1)) ≤
          1922.0 / (6728 * 0.714) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        linarith
      linarith)
  have he : ((23 / 12 + 1 : ℝ) * 3 / (3 + 1)) = 35 / 16 := by norm_num
  intro x hx; rw [← he]; exact hstep x hx

/-- **El Marraki's $O(x / (\log x)^2)$ explicit Mertens bound.** Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`M`) and
$\rho(v) = \psi(v) - \lfloor v \rfloor$ (`rho`). Assuming $|M(u)| \le u / 4345$ for
$u \ge 2160535$, $|M(u)| \le 0.10917\, u / \log u$ for $685 \le u < 2160535$,
$|\rho(v)| \le 0.00776291\, v / \log v$ for $v > e^{22}$,
$|\rho(v)| \le 8.072\, v / (\log v)^2$ for $v > 1$, and
$|\rho(v)| \le 10644\, v / (\log v)^3$ for $v > 1$, we have
$|M(x)| \le 362.7\, x / (\log x)^2$ for every real $x > 1$.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Theorem 3 corollary, pp. 421–422. -/
public theorem el_marraki_thm3_cor
    (hM0 : ∀ u, 2160535 ≤ u → |M u| ≤ u / 4345)
    (hM_mid : ∀ u, 685 ≤ u → u < 2160535 → |M u| ≤ 0.10917 * u / Real.log u)
    (hρ1 : ∀ v, Real.exp 22 < v → |rho v| ≤ 0.00776291 * v / Real.log v)
    (hρ2 : ∀ v, 1 < v → |rho v| ≤ 8.072 * v / (Real.log v) ^ 2)
    (hρ3 : ∀ v, 1 < v → |rho v| ≤ 10644 * v / (Real.log v) ^ 3) :
    ∀ x, 1 < x → |M x| ≤ 362.7 * x / (Real.log x) ^ 2 := by
  have hM2 := el_marraki_thm2 hM0 hM_mid hρ1 hρ2
  have hM3 := el_marraki_step3 hM2 hρ2
  have hM4 := el_marraki_step4 hM3 hρ2
  have hM5 := el_marraki_step5 hM4 hρ3
  have hM6 := el_marraki_step6 hM5 hρ3
  have h6728_12 : (6728 : ℝ) ^ (1 / 12 : ℝ) ≤ 2.08445 := by
    exact rpow_le_of_le_pow_eq (x := 6728) (c := 2.08445) (e := (1 / 12 : ℝ)) (p := 1) (q :=
      12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6728_316 : (5.2206 : ℝ) ≤ (6728 : ℝ) ^ (3 / 16 : ℝ) := by
    exact rpow_ge_of_pow_le_eq (x := 6728) (c := 5.2206) (e := (3 / 16 : ℝ)) (p := 3) (q :=
      16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro x hx1
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  by_cases h19 : x ≤ Real.exp 19
  · -- Case 1: `1 < x ≤ exp 19`, trivial `|M x| ≤ x < 362.7 x / (log x)^2`
    have hlogx_le : Real.log x ≤ 19 := by
      have := Real.log_le_log hx_pos h19; rwa [Real.log_exp] at this
    have hsq : (Real.log x) ^ 2 ≤ 362.7 := by nlinarith
    have h1 : |M x| ≤ x := abs_M_le_self hx_pos.le
    rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    nlinarith
  · push Not at h19
    have hx685 : (685 : ℝ) ≤ x := by
      have he19 : (685 : ℝ) ≤ Real.exp 19 := exp_ge_of_pow_le (n := 8) (by norm_num) (by norm_num)
      linarith
    by_cases h6728 : x ≤ Real.exp 6728
    · -- Case 2: `exp 19 < x ≤ exp 6728`, via Step 5 (`23/12`)
      have hlogx_le : Real.log x ≤ 6728 := by
        have := Real.log_le_log hx_pos h6728; rwa [Real.log_exp] at this
      have hpow_le : (Real.log x) ^ (1 / 12 : ℝ) ≤ 2.08445 :=
        le_trans (Real.rpow_le_rpow hlogx_pos.le hlogx_le (by norm_num)) h6728_12
      have hsplit : (Real.log x) ^ 2 =
        (Real.log x) ^ (23 / 12 : ℝ) * (Real.log x) ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_add hlogx_pos]; norm_num
      have h5 := hM5 x hx685
      have heq : 173.9913 * x / (Real.log x) ^ (23 / 12 : ℝ) =
          (173.9913 * (Real.log x) ^ (1 / 12 : ℝ)) * x / (Real.log x) ^ 2 := by
        rw [hsplit]
        have hp1 : (Real.log x) ^ (23 / 12 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
        have hp2 : (Real.log x) ^ (1 / 12 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
        field_simp
      rw [heq] at h5
      have hc : 173.9913 * (Real.log x) ^ (1 / 12 : ℝ) ≤ 362.7 := by linarith
      exact le_trans h5 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx_pos.le)
        (sq_nonneg _))
    · -- Case 3: `exp 6728 < x`, via Step 6 (`35/16`)
      push Not at h6728
      have hlogx_ge : 6728 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 6728) h6728.le; rwa [Real.log_exp] at this
      have hpow_ge : 5.2206 ≤ (Real.log x) ^ (3 / 16 : ℝ) :=
        le_trans h6728_316 (Real.rpow_le_rpow (by norm_num) hlogx_ge (by norm_num))
      have hsplit : (Real.log x) ^ (35 / 16 : ℝ) =
        (Real.log x) ^ 2 * (Real.log x) ^ (3 / 16 : ℝ) := by
        rw [← Real.rpow_two (Real.log x), ← Real.rpow_add hlogx_pos]; norm_num
      have h6 := hM6 x h6728.le
      rw [hsplit] at h6
      have hdiv : 1893.436 / (Real.log x) ^ (3 / 16 : ℝ) ≤ 362.7 := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1893.436)
          (by norm_num) hpow_ge
        linarith
      calc |M x| ≤ 1893.436 * x / ((Real.log x) ^ 2 * (Real.log x) ^ (3 / 16 : ℝ)) := h6
        _ = (1893.436 / (Real.log x) ^ (3 / 16 : ℝ)) * x / (Real.log x) ^ 2 := by ring
        _ ≤ 362.7 * x / (Real.log x) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hx_pos.le) (sq_nonneg _)

private lemma moebius_mul_four_eq_zero (k : ℕ) : μ (4 * k) = 0 := by
  unfold ArithmeticFunction.moebius
  have hns : ¬ Squarefree (4 * k) := by
    intro hsq
    have hdvd : 2 * 2 ∣ 4 * k := ⟨k, by ring⟩
    exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 hdvd)
  simp [hns]

private lemma moebius_two_mul_odd {m : ℕ} (hm : m % 2 = 1) : μ (2 * m) = -μ m := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

/-- Exact `n ↔ 2n` odd-integer cancellation for the Mertens function:
`M(N) = ∑_{N/2 < n ≤ N, n odd} μ(n)`. -/
private lemma sum_moebius_eq_odd_upper (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) =
      ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (μ n : ℝ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun n : ℕ => n % 2 = 1) (fun n : ℕ => (μ n : ℝ))).symm
  have heven : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n % 2 = 1), (μ n : ℝ) =
      -∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ m : ℝ) := by
    have hbij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n % 2 = 1), (μ n : ℝ) =
        ∑ m ∈ Finset.Icc 1 (N / 2), (μ (2 * m) : ℝ) := by
      symm
      refine Finset.sum_nbij (fun m => 2 * m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
        omega
      · intro a _ b _ h; dsimp at h; omega
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨n / 2, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro m _; rfl
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N / 2))
      (fun m : ℕ => m % 2 = 1) (fun m : ℕ => (μ (2 * m) : ℝ))]
    have hzero : ∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => ¬ m % 2 = 1), (μ (2 * m) : ℝ) = 0 :=
      by
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      have h4 : 2 * m = 4 * (m / 2) := by omega
      rw [h4, moebius_mul_four_eq_zero, Int.cast_zero]
    have hneg : ∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ (2 * m) : ℝ) =
        -∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ m : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      rw [moebius_two_mul_odd hm.2, Int.cast_neg]
    rw [hzero, add_zero, hneg]
  have hsub : (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1) ⊆
      (Finset.Icc 1 N).filter (fun n => n % 2 = 1) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    omega
  have hsdiff : (Finset.Icc 1 N).filter (fun n => n % 2 = 1) \
      (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1) =
      (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsd := Finset.sum_sdiff hsub (f := fun n : ℕ => (μ n : ℝ))
  rw [hsdiff] at hsd
  linarith

private theorem abs_M_le_three_tenths {x : ℝ} (hx : 40 ≤ x) : |M x| ≤ 0.3 * x := by
  unfold M
  set N : ℕ := ⌊x⌋₊ with hN_def
  rw [sum_moebius_eq_odd_upper N]
  have habs_le : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    by_cases hsqf : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
      push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    · have h0 : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [hsqf]
      simp [h0]
  have hcard : ((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card ≤ N / 4 + 2 := by
    have hinj : Set.InjOn (fun n : ℕ => n / 2)
        ↑((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp at heq; omega
    have hmap : ((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).image (fun n => n / 2) ⊆
        Finset.Icc ((N / 2) / 2) (N / 2) := by
      intro k hk
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hk
      obtain ⟨n, ⟨⟨hn1, hn2⟩, _⟩, rfl⟩ := hk
      simp only [Finset.mem_Icc]; omega
    have hc1 := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc1
    omega
  have hsum_le : |∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (μ n : ℝ)| ≤
      (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) := by
    calc |∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (μ n : ℝ)|
        ≤ ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), |(μ n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => habs_le n
      _ = _ := by simp
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcard_r : (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) ≤
      (N : ℝ) / 4 + 2 := by
    have h1 : (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) ≤
        ((N / 4 + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    have h2 : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
      have : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
      have h3 : (4 : ℝ) * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    push_cast at h1; linarith
  linarith

/-! ### Capstone Chain 2: Unconditional Rung 3 → Rung 4 (Section 5) → Rung 1 Ladder -/

private lemma abs_M_le_self_ladder {x : ℝ} (hx : 0 ≤ x) : |M x| ≤ x := by
  unfold M
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hsqf : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
          push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
        · have h0 : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [hsqf]
          simp [h0]
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

set_option maxHeartbeats 400000 in
-- Multi-stage explicit numerical interval verification.
private lemma el_marraki_section5_step {α : ℕ} {A B R u0 v0 : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 1 < R) (hA0 : α = 0 → A ≤ 0.3)
    (hM : ∀ u, u0 ≤ u → |M u| ≤ A * u * (Real.log (Real.log u)) ^ (2 * α) / (Real.log u) ^ α)
    (hrho : ∀ v, v0 ≤ v →
      |rho v| ≤ B * v * (Real.log v / R) ^ (1 / 4 : ℝ) / Real.exp (Real.sqrt (Real.log v / R))) :
    ∃ A' : ℝ, 0 < A' ∧ ∃ u0' : ℝ, Real.exp (Real.exp 2) ≤ u0' ∧
      ∀ x, u0' ≤ x →
        |M x| ≤ A' * x * (Real.log (Real.log x)) ^ (2 * (α + 1)) / (Real.log x) ^ (α + 1) := by
  have hR_pos : 0 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR
  -- Pick a single large `T0` making every hypothesis of Prop 8 hold for all `x ≥ exp T0`,
  -- then set `T = T0 / 0.9` and `C = exp T0` for Prop 10!
  set K_v : ℝ := Real.sqrt (max 20 (max v0 1) / R) + 3
  set T1 : ℝ := max (1024 * R ^ 2 * ((α : ℝ) + 1) ^ 4)
    ((0.8 * B * Real.sqrt ((α : ℝ) + 1) / (A * Real.log R)) ^ (5 / 4 : ℝ))
  set T2 : ℝ := max (Real.exp K_v) (max (2 * max 1600 (max u0 1)) (2 * Real.exp 2))
  set T3 : ℝ := max (((Nat.factorial (α + 2) : ℝ) / (0.034 * B)) + 1)
    (max (512 * (max 1 (2.5 * A)) ^ 2) (10 * ((α : ℝ) + 1)))
  set T0 : ℝ := max (max T1 T2) T3
  set T : ℝ := T0 / 0.9
  set C : ℝ := Real.exp T0
  have hT0_ge_T1 : T1 ≤ T0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT0_ge_T2 : T2 ≤ T0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT0_ge_T3 : T3 ≤ T0 := le_max_right _ _
  have hT0_e2 : 2 * Real.exp 2 ≤ T0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT0_ge_T2
  have hT0_pos : 0 < T0 := lt_of_lt_of_le (by positivity) hT0_e2
  have hT_pos : 0 < T := by unfold T; positivity
  have hT0_le_T : T0 ≤ T := by
    unfold T
    have h : T0 / 0.9 = 10 / 9 * T0 := by ring
    linarith only [h, hT0_pos]
  have hlogT0_ge_Kv : K_v ≤ Real.log T0 := by
    have h1 : Real.exp K_v ≤ T0 := le_trans (le_max_left _ _) hT0_ge_T2
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlogT0_gt2 : 2 < Real.log T0 := by
    have hsq_nn : 0 ≤ Real.sqrt (max 20 (max v0 1) / R) := Real.sqrt_nonneg _
    linarith [hlogT0_ge_Kv]
  -- Apply `el_marraki_prop8` at `T0` for EVERY `x ≥ C = Real.exp T0`!
  set eps0 : ℝ := (2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 +
      6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T0) ^ (3 / 2 : ℝ))
  have heps0_pos : 0 < eps0 := by
    have h1 : 0 < (2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 := by positivity
    have h2 : 0 ≤ 6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T0) ^ (3 / 2 : ℝ)) :=
      by
      have : 0 < Real.log T0 := by linarith
      positivity
    linarith
  have hN_C : ∀ u, C ≤ u →
      |N u| ≤ eps0 * u * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ α := by
    intro x hxC
    have hlogx_ge : T0 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos T0) hxC; rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hT0_pos hlogx_ge
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos T0) hxC
    set s : ℝ := Real.log (Real.log x)
    set w : ℝ := ((α : ℝ) + 1) * s - 2 * (α : ℝ) * Real.log s
    set y : ℝ := Real.exp (R * w ^ 2)
    have hs_ge_logT0 : Real.log T0 ≤ s := Real.log_le_log hT0_pos hlogx_ge
    have hs_gt2 : 2 < s := lt_of_lt_of_le hlogT0_gt2 hs_ge_logT0
    have hs_pos : 0 < s := by linarith
    have h2logs_lt_s : 2 * Real.log s < s := by
      have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < s / 2)
      rw [Real.log_div hs_pos.ne' two_ne_zero] at h2
      linarith [Real.log_two_lt_d9]
    have hw_ge_s : s ≤ w := by
      have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      have hdiff : 0 ≤ (α : ℝ) * (s - 2 * Real.log s) :=
        mul_nonneg hα_nn (by linarith only [h2logs_lt_s])
      have heq : w = s + (α : ℝ) * (s - 2 * Real.log s) := by simp only [w]; ring
      linarith only [hdiff, heq]
    have hw_pos : 0 < w := by linarith only [hs_pos, hw_ge_s]
    have hw_le : w ≤ ((α : ℝ) + 1) * s := by
      have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith only [hs_gt2])
      have hnn : 0 ≤ 2 * (α : ℝ) * Real.log s := by positivity
      simp only [w]; linarith only [hnn]
    -- Upper bound `R * w^2 ≤ (1/2) * log x` using `s ≤ 4 * (log x)^{1/4}`!
    have hs_le_4 : s ≤ 4 * (Real.log x) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div hlogx_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith only [h]
    have hs2_le : s ^ 2 ≤ 16 * Real.sqrt (Real.log x) := by
      have h1 : s ^ 2 ≤ (4 * (Real.log x) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hs_pos.le hs_le_4 2
      have h2 : ((Real.log x) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (Real.log x) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log x) ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul hlogx_pos.le]; norm_num
      have h3 : (4 * (Real.log x) ^ (1 / 4 : ℝ)) ^ 2 = 16 * ((Real.log x) ^ (1 / 4 : ℝ)) ^ 2 := by
        ring
      rw [h3, h2] at h1
      exact h1
    have hRw2_le : R * w ^ 2 ≤ 1 / 2 * Real.log x := by
      have hT1_ge : 1024 * R ^ 2 * ((α : ℝ) + 1) ^ 4 ≤ Real.log x :=
        le_trans (le_trans (le_max_left _ _) hT0_ge_T1) hlogx_ge
      have hsqrt_ge : 32 * R * ((α : ℝ) + 1) ^ 2 ≤ Real.sqrt (Real.log x) := by
        rw [Real.le_sqrt (by positivity) hlogx_pos.le]
        have hsq : (32 * R * ((α : ℝ) + 1) ^ 2) ^ 2 = 1024 * R ^ 2 * ((α : ℝ) + 1) ^ 4 := by ring
        rw [hsq]; exact hT1_ge
      have h1 : R * w ^ 2 ≤ R * (((α : ℝ) + 1) * s) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_pos.le hw_le 2) hR_pos.le
      have h2 : R * (((α : ℝ) + 1) * s) ^ 2 ≤
        16 * R * ((α : ℝ) + 1) ^ 2 * Real.sqrt (Real.log x) := by
        have : R * (((α : ℝ) + 1) * s) ^ 2 = R * ((α : ℝ) + 1) ^ 2 * s ^ 2 := by ring
        rw [this]
        have hm := mul_le_mul_of_nonneg_left hs2_le (by positivity : 0 ≤ R * ((α : ℝ) + 1) ^ 2)
        have heq : R * ((α : ℝ) + 1) ^ 2 * (16 * Real.sqrt (Real.log x)) =
            16 * R * ((α : ℝ) + 1) ^ 2 * Real.sqrt (Real.log x) := by ring
        linarith only [hm, heq]
      have h3 : 16 * R * ((α : ℝ) + 1) ^ 2 * Real.sqrt (Real.log x) ≤
          (1 / 2) * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by
        have hm := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg (Real.log x))
        have heq : 16 * R * ((α : ℝ) + 1) ^ 2 * Real.sqrt (Real.log x) =
            (1 / 2) * (32 * R * ((α : ℝ) + 1) ^ 2 * Real.sqrt (Real.log x)) := by ring
        linarith only [hm, heq]
      rw [Real.mul_self_sqrt hlogx_pos.le] at h3
      linarith only [h1, h2, h3]
    have hlogxy_ge : 1 / 2 * Real.log x ≤ Real.log (x / y) := by
      rw [Real.log_div hx_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    have hRw2_ge : max 20 (max v0 1) ≤ R * w ^ 2 := by
      have h1 : Real.sqrt (max 20 (max v0 1) / R) ≤ w := by
        linarith [hlogT0_ge_Kv, hs_ge_logT0, hw_ge_s]
      have hsq : max 20 (max v0 1) / R ≤ w ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [div_le_iff₀ hR_pos] at hsq
      linarith
    have hy20 : Real.exp 20 ≤ y := Real.exp_le_exp.mpr (le_trans (le_max_left _ _) hRw2_ge)
    have hv0 : v0 ≤ y := by
      have h1 : v0 ≤ R * w ^ 2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRw2_ge
      linarith [Real.add_one_le_exp (R * w ^ 2)]
    have hxy_ge : max 1600 (max u0 1) ≤ x / y := by
      have h1 : max 1600 (max u0 1) ≤ T0 / 2 := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT0_ge_T2
        linarith
      have h2 : T0 / 2 ≤ Real.log (x / y) := by linarith
      have h3 : Real.exp (Real.log (x / y)) = x / y :=
        Real.exp_log (div_pos hx_pos (Real.exp_pos _))
      linarith [Real.add_one_le_exp (Real.log (x / y)), h3]
    have hxy1600 : 1600 ≤ x / y := le_trans (le_max_left _ _) hxy_ge
    have hu0 : u0 ≤ x / y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxy_ge
    have h1_cond : 1 / (2 * x) < 0.017 * B * w ^ (1 / 2 : ℝ) / Real.exp w := by
      have hw12 : (1 : ℝ) ≤ w ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hexpw_le : Real.exp w ≤ (Real.log x) ^ (α + 1) := by
        have h1 : Real.exp w ≤ Real.exp (((α : ℝ) + 1) * s) := Real.exp_le_exp.mpr hw_le
        have h2 : Real.exp (((α : ℝ) + 1) * s) = (Real.log x) ^ (α + 1) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hlogx_pos, ← Nat.cast_add_one, Real.rpow_natCast]
        linarith
      have htay : (Real.log x) ^ (α + 2) / (Nat.factorial (α + 2) : ℝ) ≤ x := by
        have hs := Real.sum_le_exp_of_nonneg hlogx_pos.le (α + 3)
        rw [Real.exp_log hx_pos] at hs
        have hmem : α + 2 ∈ Finset.range (α + 3) := Finset.mem_range.mpr (Nat.lt_succ_self _)
        exact le_trans (Finset.single_le_sum
          (fun j _ => div_nonneg (pow_nonneg hlogx_pos.le j) (Nat.cast_nonneg _)) hmem) hs
      have hfact_pos : (0 : ℝ) < (Nat.factorial (α + 2) : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      have hT3_ge : (Nat.factorial (α + 2) : ℝ) / (0.034 * B) + 1 ≤ Real.log x :=
        le_trans (le_trans (le_max_left _ _) hT0_ge_T3) hlogx_ge
      have hlt : (Nat.factorial (α + 2) : ℝ) < 0.034 * B * Real.log x := by
        have h1 : (Nat.factorial (α + 2) : ℝ) / (0.034 * B) < Real.log x := by linarith
        rw [div_lt_iff₀ (by positivity)] at h1
        rw [mul_comm] at h1
        exact h1
      have hbound_x : (Real.log x) ^ (α + 1) < 0.034 * B * x := by
        have hm := mul_lt_mul_of_pos_left hlt (pow_pos hlogx_pos (α + 1))
        have hpow_succ : (Real.log x) ^ (α + 1) * Real.log x = (Real.log x) ^ (α + 2) :=
          (pow_succ (Real.log x) (α + 1)).symm
        have h1 : (Real.log x) ^ (α + 1) * (Nat.factorial (α + 2) : ℝ) <
            0.034 * B * (Real.log x) ^ (α + 2) := by
          calc (Real.log x) ^ (α + 1) * (Nat.factorial (α + 2) : ℝ)
              < (Real.log x) ^ (α + 1) * (0.034 * B * Real.log x) := hm
            _ = 0.034 * B * ((Real.log x) ^ (α + 1) * Real.log x) := by ring
            _ = 0.034 * B * (Real.log x) ^ (α + 2) := by rw [hpow_succ]
        have h2 : (Real.log x) ^ (α + 1) <
          0.034 * B * ((Real.log x) ^ (α + 2) / (Nat.factorial (α + 2) : ℝ)) := by
          rw [← mul_div_assoc, lt_div_iff₀ hfact_pos]; exact h1
        have h3 := mul_le_mul_of_nonneg_left htay (by positivity : 0 ≤ 0.034 * B)
        linarith
      rw [div_lt_div_iff₀ (by positivity) (Real.exp_pos w), one_mul]
      calc Real.exp w ≤ (Real.log x) ^ (α + 1) := hexpw_le
        _ < 0.034 * B * x := hbound_x
        _ = 0.017 * B * 1 * (2 * x) := by ring
        _ ≤ 0.017 * B * w ^ (1 / 2 : ℝ) * (2 * x) := by
            have := mul_le_mul_of_nonneg_left hw12 (by positivity : 0 ≤ 0.017 * B)
            exact mul_le_mul_of_nonneg_right this (by positivity)
    have h2_cond : 2.5 * A ≤ (Real.log (x / y)) ^ α / (Real.log (Real.log (x / y))) ^ (2 * α) := by
      rcases Nat.eq_zero_or_pos α with rfl | hα1
      · simp only [pow_zero, mul_zero, div_one]
        have := hA0 rfl; linarith
      · have hlogxy_pos : 0 < Real.log (x / y) := by linarith
        have hlogxy_ge_T02 : T0 / 2 ≤ Real.log (x / y) := by linarith
        have hll_pos : 0 < Real.log (Real.log (x / y)) := by
          have he2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
          have : (1 : ℝ) < Real.log (x / y) := by linarith [Real.exp_one_gt_d9]
          exact Real.log_pos this
        have hll_le : Real.log (Real.log (x / y)) ≤ 4 * (Real.log (x / y)) ^ (1 / 4 : ℝ) := by
          have := Real.log_le_rpow_div hlogxy_pos.le (by norm_num : (0 : ℝ) < 1 / 4); linarith
        have hll2_le : (Real.log (Real.log (x / y))) ^ 2 ≤ 16 * Real.sqrt (Real.log (x / y)) := by
          have h1 := pow_le_pow_left₀ hll_pos.le hll_le 2
          have h2 : ((Real.log (x / y)) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (Real.log (x / y)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogxy_pos.le]; norm_num
          have h3 : (4 * (Real.log (x / y)) ^ (1 / 4 : ℝ)) ^ 2 =
              16 * ((Real.log (x / y)) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          rw [h3, h2] at h1
          exact h1
        have hbase_ge : max 1 (2.5 * A) ≤ Real.log (x / y) / (Real.log (Real.log (x / y))) ^ 2 := by
          have hT3_sq : 512 * (max 1 (2.5 * A)) ^ 2 ≤ T0 :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT0_ge_T3
          have hsq_ge : 16 * max 1 (2.5 * A) ≤ Real.sqrt (Real.log (x / y)) := by
            rw [Real.le_sqrt (by positivity) hlogxy_pos.le]
            linarith [show (16 * max 1 (2.5 * A)) ^ 2 = 256 * (max 1 (2.5 * A)) ^ 2 by ring]
          rw [le_div_iff₀ (sq_pos_of_pos hll_pos)]
          calc max 1 (2.5 * A) * (Real.log (Real.log (x / y))) ^ 2
              ≤ max 1 (2.5 * A) * (16 * Real.sqrt (Real.log (x / y))) :=
                mul_le_mul_of_nonneg_left hll2_le (by positivity)
            _ = (16 * max 1 (2.5 * A)) * Real.sqrt (Real.log (x / y)) := by ring
            _ ≤ Real.sqrt (Real.log (x / y)) * Real.sqrt (Real.log (x / y)) :=
                mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg _)
            _ = Real.log (x / y) := Real.mul_self_sqrt hlogxy_pos.le
        have hpow_ge : (max 1 (2.5 * A)) ^ α ≤
            (Real.log (x / y) / (Real.log (Real.log (x / y))) ^ 2) ^ α :=
          pow_le_pow_left₀ (by positivity) hbase_ge α
        rw [div_pow, ← pow_mul] at hpow_ge
        have h1_le_pow : max 1 (2.5 * A) ≤ (max 1 (2.5 * A)) ^ α :=
          le_self_pow₀ (le_max_left _ _) hα1.ne'
        exact le_trans (le_max_right _ _) (le_trans h1_le_pow hpow_ge)
    exact (el_marraki_prop8 hA hB hR hM hrho
      (by
        have h1 : 1024 * R ^ 2 * ((α : ℝ) + 1) ^ 4 ≤ T0 :=
          le_trans (le_max_left _ _) hT0_ge_T1
        have hnn : 0 ≤ R ^ 2 * ((α : ℝ) + 1) ^ 4 :=
          mul_nonneg (sq_nonneg R) (pow_nonneg (by positivity) 4)
        calc 4 * R ^ 2 * ((α : ℝ) + 1) ^ 4
            = 4 * (R ^ 2 * ((α : ℝ) + 1) ^ 4) := by ring
          _ ≤ 1024 * (R ^ 2 * ((α : ℝ) + 1) ^ 4) := by linarith only [hnn]
          _ = 1024 * R ^ 2 * ((α : ℝ) + 1) ^ 4 := by ring
          _ ≤ T0 := h1)
      (le_trans (le_max_right _ _) hT0_ge_T1)
      hxC hT0_e2 hy20 hxy1600 hu0 hv0 h1_cond h2_cond).le
  -- Now apply `el_marraki_prop10` with `C = Real.exp T0`, `T = T0 / 0.9`, `eps = eps0`, `K_C = 1`!
  have hC_ge : Real.exp (Real.exp 2) ≤ C :=
    Real.exp_le_exp.mpr (by linarith [Real.exp_pos 2])
  have hlogC_eq : Real.log C = T0 := Real.log_exp T0
  have hCT : Real.log C ≤ 0.9 * T := by
    rw [hlogC_eq]; unfold T; rw [mul_div_cancel₀ _ (by norm_num)]
  have haT : 10 * ((α : ℝ) + 1) ≤ T := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT0_ge_T3
    linarith
  have hMC : |M C| ≤ 1 * C := by simpa using abs_M_le_self_ladder (Real.exp_pos T0).le
  have hN_T : ∀ u, Real.exp T ≤ u →
      |N u| ≤ eps0 * u * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ α :=
    fun u hu => hN_C u (le_trans (Real.exp_le_exp.mpr hT0_le_T) hu)
  set A' : ℝ :=
    eps0 + (1 + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) *
      (C * T ^ (α + 1) / (Real.exp T * (Real.log T) ^ (2 * α + 2))) +
    eps0 * T ^ (α + 1) * (Real.log (Real.log C)) ^ (2 * α + 2) /
      ((Real.log C) ^ (α + 2) * Real.exp (T / 10) * (Real.log T) ^ (2 * α + 2)) +
    eps0 / ((0.9 : ℝ) ^ (α + 2) * T)
  have hA'_pos : 0 < A' := by
    have hlogC_pos : 0 < Real.log C := by rw [hlogC_eq]; exact hT0_pos
    have hllC_pos : 0 < Real.log (Real.log C) := by rw [hlogC_eq]; linarith only [hlogT0_gt2]
    have hlogT_pos : 0 < Real.log T :=
      lt_of_lt_of_le (by linarith only [hlogT0_gt2]) (Real.log_le_log hT0_pos hT0_le_T)
    have ht1 : 0 ≤ (1 + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) *
        (C * T ^ (α + 1) / (Real.exp T * (Real.log T) ^ (2 * α + 2))) := by
      have hC_pos : 0 < C := Real.exp_pos T0
      positivity
    have ht2 : 0 ≤ eps0 * T ^ (α + 1) * (Real.log (Real.log C)) ^ (2 * α + 2) /
        ((Real.log C) ^ (α + 2) * Real.exp (T / 10) * (Real.log T) ^ (2 * α + 2)) := by positivity
    have ht3 : 0 ≤ eps0 / ((0.9 : ℝ) ^ (α + 2) * T) := by positivity
    simp only [A']
    linarith only [heps0_pos, ht1, ht2, ht3]
  refine ⟨A', hA'_pos, Real.exp T, le_trans hC_ge (Real.exp_le_exp.mpr hT0_le_T), fun x hxT => ?_⟩
  have h10 := el_marraki_prop10 (α := α) (C := C) (K_C := 1) (eps0 := eps0) (eps := eps0) (T := T)
    hC_ge zero_le_one heps0_pos heps0_pos hCT haT hMC hN_C hN_T hxT
  simpa only [show 2 * (α + 1) = 2 * α + 2 by ring] using h10

/-- **El Marraki Section 5 induction to every logarithmic power.** Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`M`) and
$\rho(v) = \psi(v) - \lfloor v \rfloor$ (`rho`). Given any explicit zero-free-region prime number
theorem estimate of the form
$|\rho(v)| \le B v (\log v / R)^{1/4} \exp(-\sqrt{\log v / R})$ for $v \ge v_0$ with $B > 0$
and $R > 1$, for every natural number $k$ there exist constants $C > 0$ and $x_0 \ge 2$ such that
$|M(x)| \le C x / (\log x)^k$ for all $x \ge x_0$.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Section 5, Propositions 8 and 10. -/
public theorem mertens_all_powers_of_el_marraki_pnt {B R v0 : ℝ} (hB : 0 < B) (hR : 1 < R)
    (hrho : ∀ v, v0 ≤ v →
      |rho v| ≤ B * v * (Real.log v / R) ^ (1 / 4 : ℝ) / Real.exp (Real.sqrt (Real.log v / R)))
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → |M x| ≤ C * x / (Real.log x) ^ k := by
  have hsec5 : ∀ α : ℕ, ∃ A : ℝ, 0 < A ∧ ∃ u0 : ℝ, Real.exp (Real.exp 2) ≤ u0 ∧
      ∀ x : ℝ, u0 ≤ x →
        |M x| ≤ A * x * (Real.log (Real.log x)) ^ (2 * α) / (Real.log x) ^ α := by
    intro α
    induction α with
    | zero =>
      refine ⟨0.3, by norm_num, max 40 (Real.exp (Real.exp 2)), le_max_right _ _, fun x hx => ?_⟩
      simp only [mul_zero, pow_zero, mul_one, div_one]
      exact abs_M_le_three_tenths (le_trans (le_max_left _ _) hx)
    | succ j ih =>
      rcases j with _ | j'
      · refine el_marraki_section5_step (α := 0) (A := 0.3) (B := B) (R := R)
          (u0 := max 40 (Real.exp (Real.exp 2))) (v0 := v0)
          (by norm_num) hB hR (fun _ => le_rfl) ?_ hrho
        intro u hu
        simp only [mul_zero, pow_zero, mul_one, div_one]
        exact abs_M_le_three_tenths (le_trans (le_max_left _ _) hu)
      · obtain ⟨A, hA, u0, _, hM⟩ := ih
        exact el_marraki_section5_step hA hB hR (fun h => absurd h (Nat.succ_ne_zero j')) hM hrho
  obtain ⟨A, hA, u0, _, hM⟩ := hsec5 (k + 1)
  set m : ℕ := 2 * (k + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mul_pos two_pos (Nat.succ_pos k)
  refine ⟨A * (m : ℝ) ^ m, by positivity, max u0 (Real.exp (Real.exp 2)), ?_, fun x hx => ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.exp (Real.exp 2) := by
      have he2 : (1 : ℝ) ≤ Real.exp 2 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr he2]
    exact le_trans h1 (le_max_right _ _)
  · have hxu0 : u0 ≤ x := le_trans (le_max_left _ _) hx
    have hxe2 : Real.exp (Real.exp 2) ≤ x := le_trans (le_max_right _ _) hx
    have hlogx_ge : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hxe2; rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 2) hlogx_ge
    have hll_pos : 0 < Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 2) hlogx_ge; rw [Real.log_exp] at this; linarith
    have hll_le : Real.log (Real.log x) ≤ (m : ℝ) * (Real.log x) ^ (1 / (m : ℝ)) := by
      have h := Real.log_le_rpow_div hlogx_pos.le (one_div_pos.mpr hm_pos)
      have h2 : (Real.log x) ^ (1 / (m : ℝ)) / (1 / (m : ℝ)) =
          (m : ℝ) * (Real.log x) ^ (1 / (m : ℝ)) := by
        field_simp [hm_pos.ne']
      linarith
    have hll_pow : (Real.log (Real.log x)) ^ m ≤ (m : ℝ) ^ m * Real.log x := by
      have h1 := pow_le_pow_left₀ hll_pos.le hll_le m
      rw [mul_pow, ← Real.rpow_natCast ((Real.log x) ^ (1 / (m : ℝ))) m,
        ← Real.rpow_mul hlogx_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h1
      exact h1
    have hMk1 := hM x hxu0
    calc |M x| ≤ A * x * (Real.log (Real.log x)) ^ m / (Real.log x) ^ (k + 1) := hMk1
      _ ≤ A * x * ((m : ℝ) ^ m * Real.log x) / (Real.log x) ^ (k + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hll_pow (mul_nonneg hA.le (lt_of_lt_of_le (Real.exp_pos _)
              hxe2).le))
            (pow_nonneg hlogx_pos.le _)
      _ = (A * (m : ℝ) ^ m) * x / (Real.log x) ^ k := by
          rw [pow_succ]; field_simp [hlogx_pos.ne']

end MetaMathlibExt.ElMarraki
