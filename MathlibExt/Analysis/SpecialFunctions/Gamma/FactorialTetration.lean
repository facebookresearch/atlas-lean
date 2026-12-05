/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Iterated factorials as tetrations

For positive heights, each iterate of factorial starting at `k ≥ 3` is a power tower
of the same height with a suitable real base. The bases converge to a limit at most `k!`.
-/

namespace MetaMathlibExt

open Filter Real Set Topology

private theorem factorial_add_two_le (n : ℕ) : (n + 2).factorial ≤ 2 * (n + 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    change (n + 2 + 1).factorial ≤ 2 * (n + 2 + 1) ^ (n + 1)
    rw [Nat.factorial_succ, pow_succ]
    calc
      _ ≤ (n + 2 + 1) * (2 * (n + 2) ^ n) := Nat.mul_le_mul_left _ ih
      _ ≤ (n + 2 + 1) * (2 * (n + 2 + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
      _ = _ := by ac_rfl

-- This bound propagates the stronger tower estimate, not just `m! ≤ m^m`.
private theorem factorial_mul_log_le_pow {m : ℕ} (hm : 2 ≤ m) :
    (m.factorial : ℝ) * log (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hfac₀ : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hlog₀ : 0 ≤ log (m.factorial : ℝ) := log_nonneg (by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m))
  have hfac : (m.factorial : ℝ) ≤ 2 * (m : ℝ) ^ (m - 2) := by
    exact_mod_cast (show m.factorial ≤ 2 * m ^ (m - 2) from by
      simpa only [Nat.sub_add_cancel hm] using factorial_add_two_le (m - 2))
  have hlog : log (m.factorial : ℝ) ≤ (m : ℝ) * log (m : ℝ) := by
    rw [← log_pow]
    exact log_le_log hfac₀ (by exact_mod_cast Nat.factorial_le_pow m)
  have hlog_half : log (m : ℝ) ≤ (m : ℝ) / 2 := by
    have h₁ := log_le_sub_one_of_pos (div_pos hm₀ (by norm_num : (0 : ℝ) < 2))
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [log_div hm₀.ne' (by norm_num)] at h₁
    linarith
  calc
    _ ≤ (2 * (m : ℝ) ^ (m - 2)) * ((m : ℝ) * ((m : ℝ) / 2)) :=
      mul_le_mul hfac (hlog.trans (mul_le_mul_of_nonneg_left hlog_half hm₀.le)) hlog₀
        (by positivity)
    _ = (m : ℝ) ^ (m - 2) * (m : ℝ) ^ (2 : ℕ) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hm]

private theorem exp_one_le_four : exp 1 ≤ 4 := by
  apply (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)).mp
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
  norm_num at h ⊢
  linarith

private noncomputable def powerTower (a : ℝ) (n : ℕ) : ℝ := (fun x : ℝ => a ^ x)^[n] 1

private theorem powerTower_succ (a : ℝ) (n : ℕ) :
    powerTower a (n + 1) = a ^ powerTower a n :=
  Function.iterate_succ_apply' (fun x : ℝ => a ^ x) n 1

private theorem powerTower_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < powerTower a n := by
  cases n with
  | zero => simp [powerTower]
  | succ n => rw [powerTower_succ]; exact rpow_pos_of_pos ha _

private theorem powerTower_monotoneOn (n : ℕ) :
    MonotoneOn (fun a : ℝ => powerTower a n) (Ici 1) := by
  intro a ha b hb hab
  induction n with
  | zero => rfl
  | succ n ih =>
    have ha₀ : 0 < a := zero_lt_one.trans_le ha
    change powerTower a (n + 1) ≤ powerTower b (n + 1)
    rw [powerTower_succ, powerTower_succ]
    exact (rpow_le_rpow ha₀.le hab (powerTower_pos ha₀ n).le).trans
      (rpow_le_rpow_of_exponent_le hb ih)

private theorem powerTower_continuousOn (n : ℕ) :
    ContinuousOn (fun a : ℝ => powerTower a n) (Ioi 0) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hlog : ContinuousOn log (Ioi 0) :=
      continuousOn_id.log fun _ ha => (mem_Ioi.mp ha).ne'
    refine (continuous_exp.comp_continuousOn (hlog.mul ih)).congr ?_
    intro a ha
    change powerTower a (n + 1) = exp (log a * powerTower a n)
    rw [powerTower_succ, rpow_def_of_pos (mem_Ioi.mp ha)]

private theorem powerTower_threshold_le (n : ℕ) : powerTower (exp (1 / exp 1)) n ≤ exp 1 := by
  have hc : 1 < exp (1 / exp 1) := one_lt_exp_iff.mpr (by positivity)
  induction n with
  | zero => exact (one_lt_exp_iff.mpr zero_lt_one).le
  | succ n ih =>
    rw [powerTower_succ]
    calc
      _ ≤ exp (1 / exp 1) ^ exp 1 := rpow_le_rpow_of_exponent_le hc.le ih
      _ = exp 1 := by rw [← exp_mul, div_mul_cancel₀ _ (exp_pos _).ne']

/-- **Iterated factorials as tetrations.** Let $k \ge 3$ be a natural number and $F_n(k)$ the
$n$-fold iterated factorial of $k$; for a real number $\beta$ let $\beta \uparrow\uparrow n$ be
the $n$-fold iterate of $x \mapsto \beta^x$ starting at $1$. Then there is a sequence $(b_n)$ of
real numbers such that $b_n > e^{1/e}$ and $F_n(k) = b_n \uparrow\uparrow n$ for every
$n \ge 1$, and $(b_n)$ converges to a limit $b \le k!$.

The case $n = 0$ is excluded, as the paper defines power towers only for $n \ge 1$.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 8 (`jis-2025-25.2.8-thm-8`). -/
public theorem exists_iterate_factorial_eq_tetration {k : ℕ} (hk : 3 ≤ k) :
    ∃ b : ℕ → ℝ, (∀ n ≥ 1, Real.exp (1 / Real.exp 1) < b n ∧
        ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => b n ^ x)^[n] 1) ∧
      ∃ L ≤ ((k.factorial : ℕ) : ℝ), Tendsto b atTop (𝓝 L) := by
  let B : ℝ := k.factorial
  let F : ℕ → ℕ := fun n => Nat.factorial^[n] k
  let c := exp (1 / exp 1)
  have hstep (n : ℕ) : F (n + 1) = (F n).factorial :=
    Function.iterate_succ_apply' Nat.factorial n k
  have hF1 : F 1 = k.factorial := by simp [F]
  have hF (n : ℕ) : k + n ≤ F n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep]
      exact Nat.succ_le_of_lt (ih.trans_lt (Nat.lt_factorial_self
        (hk.trans ((Nat.le_add_right k n).trans ih))))
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n => by
    rw [hstep]
    exact Nat.self_le_factorial _
  have hFbound {n : ℕ} (hn : 1 ≤ n) : B ≤ (F n : ℝ) := by
    have h := hFmono hn
    rw [hF1] at h
    change (k.factorial : ℝ) ≤ (F n : ℝ)
    exact_mod_cast h
  have hB₆ : (6 : ℝ) ≤ B := by
    have h := Nat.factorial_le hk
    change 6 ≤ k.factorial at h
    change (6 : ℝ) ≤ (k.factorial : ℝ)
    exact_mod_cast h
  have heB : exp 1 < B := exp_one_le_four.trans_lt (by linarith)
  have hB₁ : 1 < B := by linarith
  have hB₀ : 0 < B := by linarith
  have hlogB : 1 ≤ log B := (le_log_iff_exp_le hB₀).mpr heB.le
  have hlogB₀ : 0 < log B := zero_lt_one.trans_le hlogB
  have hc : 1 < c := one_lt_exp_iff.mpr (by positivity)
  have hce : c < exp 1 := exp_lt_exp.mpr ((div_lt_one (exp_pos _)).mpr
    (one_lt_exp_iff.mpr zero_lt_one))
  have hcB := hce.trans heB
  -- Start at height one, where the tower and `F₁ log_B F₁` both equal `B`.
  have hstrong (n : ℕ) : (F (n + 1) : ℝ) * (log (F (n + 1) : ℝ) / log B) ≤
      powerTower B (n + 1) := by
    induction n with
    | zero =>
      change (F 1 : ℝ) * (log (F 1 : ℝ) / log B) ≤ powerTower B (0 + 1)
      rw [hF1, powerTower_succ B 0]
      change B * (log B / log B) ≤ B ^ (1 : ℝ)
      simp [hlogB₀.ne']
    | succ n ih =>
      let m := F (n + 1)
      have hm : 2 ≤ m := by
        dsimp [m]
        exact (show 2 ≤ k + (n + 1) by omega).trans (hF (n + 1))
      have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [hstep (n + 1), powerTower_succ]
      change (m.factorial : ℝ) * (log (m.factorial : ℝ) / log B) ≤ B ^ powerTower B (n + 1)
      calc
        _ ≤ (m.factorial : ℝ) * log (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (div_le_self (log_nonneg (by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m))) hlogB) (by positivity)
        _ ≤ (m : ℝ) ^ m := factorial_mul_log_le_pow hm
        _ = B ^ ((m : ℝ) * (log (m : ℝ) / log B)) := by
          rw [← rpow_natCast, rpow_def_of_pos hm₀, rpow_def_of_pos hB₀]
          congr 1
          field_simp
        _ ≤ _ := rpow_le_rpow_of_exponent_le hB₁.le ih
  have hupper {n : ℕ} (hn : 1 ≤ n) : (F n : ℝ) ≤ powerTower B n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 j]
    exact (le_mul_of_one_le_right (by positivity) ((one_le_div hlogB₀).mpr
      (log_le_log hB₀ (hFbound (Nat.succ_pos j))))).trans (hstrong j)
  have hchoose (n : ℕ) : ∃ a, c < a ∧ a ≤ B ∧ (1 ≤ n → (F n : ℝ) = powerTower a n) := by
    by_cases hn : 1 ≤ n
    · have hlow : powerTower c n < (F n : ℝ) :=
        (powerTower_threshold_le n).trans_lt (heB.trans_le (hFbound hn))
      have hcont : ContinuousOn (fun a : ℝ => powerTower a n) (Icc c B) :=
        (powerTower_continuousOn n).mono fun _ ha => (zero_lt_one.trans hc).trans_le ha.1
      obtain ⟨a, ha, heq⟩ := intermediate_value_Icc hcB.le hcont ⟨hlow.le, hupper hn⟩
      refine ⟨a, lt_of_le_of_ne ha.1 ?_, ha.2, fun _ => heq.symm⟩
      intro h
      rw [← h] at heq
      exact hlow.ne heq
    · exact ⟨B, hcB, le_rfl, fun h => (hn h).elim⟩
  choose b hb₁ hb₂ hb₃ using hchoose
  -- Eventually factorial exceeds exponentiation with any of the chosen bases.
  have hlarge : ∀ᶠ m : ℕ in atTop, B ^ m < (m.factorial : ℝ) := by
    have hlim := (Real.summable_pow_div_factorial B).tendsto_atTop_zero
    filter_upwards [hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
      with m hm
    exact (div_lt_one (by exact_mod_cast Nat.factorial_pos m)).mp hm
  have hFtop : Tendsto F atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_left n k).trans (hF n)) tendsto_id
  have hinc : ∀ᶠ n : ℕ in atTop, b n < b (n + 1) := by
    filter_upwards [hFtop.eventually hlarge, eventually_ge_atTop (1 : ℕ)] with n hn h₁
    have htower : powerTower (b n) (n + 1) < powerTower (b (n + 1)) (n + 1) := by
      rw [← hb₃ _ (Nat.le_succ_of_le h₁), hstep n, powerTower_succ, ← hb₃ n h₁, rpow_natCast]
      exact (pow_le_pow_left₀ (zero_lt_one.trans (hc.trans (hb₁ n))).le (hb₂ n) _).trans_lt hn
    exact lt_of_not_ge fun h => htower.not_ge
      (powerTower_monotoneOn (n + 1) (hc.trans (hb₁ (n + 1))).le (hc.trans (hb₁ n)).le h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hinc
  let tail : ℕ → ℝ := fun n => b (n + N)
  have hmono : Monotone tail := monotone_nat_of_le_succ fun n => by
    change b (n + N) ≤ b (n + 1 + N)
    rw [Nat.add_right_comm n 1 N]
    exact (hN (n + N) (Nat.le_add_left N n)).le
  have hub : B ∈ upperBounds (range tail) := by
    rintro _ ⟨n, rfl⟩
    exact hb₂ (n + N)
  refine ⟨b, fun n hn => ⟨hb₁ n, hb₃ n hn⟩, ⨆ n, tail n, ciSup_le (fun n => hb₂ (n + N)), ?_⟩
  exact (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup hmono ⟨B, hub⟩)

end MetaMathlibExt
