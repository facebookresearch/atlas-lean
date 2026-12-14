/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A normalized Abel function for the reciprocal-increment recurrence -/

public section

open Set Filter Function
open scoped Topology

namespace Real

private noncomputable abbrev step (x : ℝ) := x + x⁻¹
private noncomputable abbrev orbit (x : ℝ) (n : ℕ) := step^[n] x
private noncomputable abbrev coord (x : ℝ) := x^2 - log x
private noncomputable abbrev remn (x : ℝ) (n : ℕ) := coord (orbit x n) - 2*n
private noncomputable def clock (x : ℝ) := ⨆ n, remn x n

private lemma orbit_succ (x : ℝ) (n : ℕ) : orbit x (n+1) = step (orbit x n) :=
  iterate_succ_apply' ..

private lemma orbit_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < orbit x n := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [orbit_succ]; exact add_pos ih (inv_pos.mpr ih)

private lemma step_sq {x : ℝ} (hx : 0 < x) : (step x)^2 = x^2 + 2 + (x^2)⁻¹ := by
  unfold step; field_simp; ring

private lemma growth {x : ℝ} (hx : 0 < x) (n : ℕ) : x^2 + 2*n ≤ (orbit x n)^2 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit_succ, step_sq (orbit_pos hx n), Nat.cast_succ]
    linarith [inv_nonneg.mpr (sq_nonneg (orbit x n))]

private lemma escape {x : ℝ} (hx : 0 < x) : Tendsto (orbit x) atTop atTop := by
  rw [tendsto_atTop]; intro b
  obtain ⟨N,hN⟩ := exists_nat_ge (b^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : b^2 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  nlinarith [growth hx n, orbit_pos hx n, sq_nonneg x, (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

-- The positive drift is paid for by the decrease of the inverse square, so the tail telescopes.
private lemma increment {x : ℝ} (hx : 0 < x) :
    0 ≤ coord (step x) - coord x - 2 ∧
      coord (step x) - coord x - 2 ≤ (x^2)⁻¹ - ((step x)^2)⁻¹ := by
  let t := (x^2)⁻¹
  have ht : 0 < t := inv_pos.mpr (sq_pos_of_pos hx)
  have h1 : 0 < 1+t := by linarith
  have he : step x = x*(1+t) := by dsimp [step,t]; field_simp
  have hd : coord (step x) - coord x - 2 = t - log (1+t) := by
    simp only [coord, step_sq hx]; rw [he, log_mul hx.ne' h1.ne']; dsimp [t]; ring
  have hlow := log_le_sub_one_of_pos h1
  have hhigh := one_sub_inv_le_log_of_pos h1
  rw [hd, he, mul_pow, mul_inv_rev]; change 0 ≤ _ ∧ _ ≤ t - ((1+t)^2)⁻¹*t
  constructor
  · linarith
  · have hbound : ((1+t)^2)⁻¹*t ≤ 1 - (1+t)⁻¹ := by
      field_simp; nlinarith [sq_nonneg t]
    linarith

private lemma brackets {x : ℝ} (hx : 0 < x) : Monotone (remn x) ∧
    Antitone (fun n => remn x n + ((orbit x n)^2)⁻¹) := by
  constructor
  · apply monotone_nat_of_le_succ; intro n
    dsimp only [remn]; rw [orbit_succ, Nat.cast_succ]; linarith [(increment (orbit_pos hx n)).1]
  · apply antitone_nat_of_succ_le; intro n
    dsimp only [remn]; rw [orbit_succ, Nat.cast_succ]; linarith [(increment (orbit_pos hx n)).2]

private lemma clock_bounds {x : ℝ} (hx : 0 < x) (n : ℕ) :
    remn x n ≤ clock x ∧ clock x ≤ remn x n + ((orbit x n)^2)⁻¹ := by
  obtain ⟨hm,ha⟩ := brackets hx
  have h (i j : ℕ) : remn x i ≤ remn x j + ((orbit x j)^2)⁻¹ := by
    apply (hm (le_max_left i j)).trans
    apply le_trans _ (ha (le_max_right i j)); exact le_add_of_nonneg_right (by positivity)
  exact ⟨le_ciSup ⟨_, fun _ ⟨i,hi⟩ => hi ▸ h i 0⟩ n, ciSup_le fun i => h i n⟩

private lemma converges {x : ℝ} (hx : 0 < x) : Tendsto (remn x) atTop (𝓝 (clock x)) :=
  tendsto_atTop_ciSup (brackets hx).1 ⟨_, fun _ ⟨i, hi⟩ => hi ▸ (clock_bounds hx i).1⟩

/-- **Normalized Abel function for a reciprocal increment.** Write $T(x)=x+1/x$ for $x>0$.
There is a continuous real function $A$ on $(0,\infty)$ such that $A(T(x))=A(x)+2$ and
$0\le A(x)-(x^2-\log x)\le 1/x^2$ for every $x>0$. Every real function $G$ on the positive
half-line satisfying the same translation equation and $G(x)-(x^2-\log x)\to0$ at infinity
agrees with $A$ there.

Source: proved here. -/
theorem exists_reciprocal_step_abel : ∃ A : ℝ → ℝ, ContinuousOn A (Ioi 0) ∧
    (∀ x > 0, A (x + x⁻¹) = A x + 2) ∧ (∀ x > 0, 0 ≤ A x - (x^2 - log x) ∧
      A x - (x^2 - log x) ≤ (x^2)⁻¹) ∧ ∀ G : ℝ → ℝ,
      (∀ x > 0, G (x + x⁻¹) = G x + 2) → Tendsto (fun x => G x - (x^2 - log x)) atTop (𝓝 0) →
      EqOn G A (Ioi 0) := by
  have hc : ContinuousOn step (Ioi 0) := continuousOn_id.add (continuousOn_id.inv₀ fun _ hx =>
    ne_of_gt hx)
  have hm : MapsTo step (Ioi 0) (Ioi 0) := fun x hx => add_pos hx (inv_pos.mpr hx)
  have hunif : TendstoUniformlyOn (fun n x => remn x n) clock atTop (Ioi 0) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have he : ε⁻¹ < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    have hg : ε⁻¹ < (orbit x n)^2 := by nlinarith [growth hx n, sq_nonneg x]
    have hb := clock_bounds hx n
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb.1)]
    exact (sub_le_iff_le_add'.mpr hb.2).trans_lt (by simpa using (inv_lt_inv₀
      (sq_pos_of_pos (orbit_pos hx n)) (inv_pos.mpr hε)).mpr hg)
  refine ⟨clock, hunif.continuousOn (Frequently.of_forall fun n => ?_), ?_, ?_, ?_⟩
  · have h := hc.iterate hm n
    exact ((h.pow 2).sub (h.log (fun x hx => (orbit_pos hx n).ne'))).sub continuousOn_const
  · intro x hx
    have he (n : ℕ) : remn (step x) n = remn x (n+1) + 2 := by
      simp only [remn, orbit, iterate_succ_apply, Nat.cast_succ]; ring
    apply tendsto_nhds_unique (converges (hm hx))
    simpa only [Function.comp_def, ← he] using
      (((converges hx).comp (tendsto_add_atTop_nat 1)).add_const 2)
  · intro x hx
    have hb := clock_bounds hx 0; simp [remn, orbit, coord] at hb; constructor <;> linarith
  · intro G hG hlim x hx
    have eg (n : ℕ) : G (orbit x n) = G x + 2*n := by
      induction n with
      | zero => simp [orbit]
      | succ n ih => rw [orbit_succ, hG _ (orbit_pos hx n), ih, Nat.cast_succ]; ring
    have H := (converges hx).add (hlim.comp (escape hx))
    have e (n : ℕ) : remn x n + (G (orbit x n) - coord (orbit x n)) = G x := by
      dsimp only [remn]; rw [eg]; ring
    change Tendsto (fun n => remn x n + (G (orbit x n) - coord (orbit x n)))
      atTop (𝓝 (clock x + 0)) at H
    simpa only [e, add_zero, tendsto_const_nhds_iff] using H

private lemma orbit_ratio {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (orbit x n)^2 / n) atTop (𝓝 2) := by
  have ht := escape hx
  have hs : Tendsto (fun n => (orbit x n)^2) atTop atTop := (tendsto_pow_atTop (by decide)).comp ht
  have hl : Tendsto (fun u : ℝ => log u / u) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h₁ := (hl.comp ht).div_atTop ht
  have h₂ := (converges hx).div_atTop hs
  have h : Tendsto (fun n : ℕ => (2*n) / (orbit x n)^2) atTop (𝓝 1) := by
    have H := ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁).sub h₂
    simp only [sub_zero] at H
    apply H.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, remn, coord]; field_simp [(orbit_pos hx n).ne']; ring
  have H := (h.inv₀ one_ne_zero).const_mul 2
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using H

/-- **The logarithmic correction for reciprocal-step iterates.** For $x_0=x>0$ let
$x_{n+1}=x_n+1/x_n$. There is a constant $C$ between $x^2-\log x+\tfrac12\log 2$ and
$x^2-\log x+\tfrac12\log 2+1/x^2$, inclusive, such that for real $d,L$ the sequence
$x_n^2-2n-d\log n$ tends to $L$ exactly when $d=1/2$ and $L=C$.

Source: proved here. -/
theorem reciprocal_step_log_correction {x : ℝ} (hx : 0 < x) :
    let u (n : ℕ) := (fun y : ℝ => y + y⁻¹)^[n] x
    ∃ C : ℝ, C ∈ Icc (x^2 - log x + log 2 / 2) (x^2 - log x + log 2 / 2 + (x^2)⁻¹) ∧
      ∀ d L : ℝ, Tendsto (fun n : ℕ => (u n)^2 - 2*n - d * log n) atTop (𝓝 L) ↔
        d = 1/2 ∧ L = C := by
  intro u
  let C := clock x + log 2 / 2
  refine ⟨C, ?_, ?_⟩
  · have hb := clock_bounds hx 0; simp only [remn, orbit, iterate_zero_apply, coord, Nat.cast_zero,
      mul_zero, sub_zero] at hb
    dsimp [C]; constructor <;> linarith
  have hlog := (continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp (orbit_ratio hx)
  have hr := hlog.div_const 2
  have H : Tendsto (fun n : ℕ => (u n)^2 - 2*n - (1/2) * log n) atTop (𝓝 C) := by
    apply ((converges hx).add hr).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, remn, coord, log_div (pow_ne_zero 2 (orbit_pos hx n).ne')
      (Nat.cast_ne_zero.mpr hn.ne'), log_pow, u, orbit]; push_cast; ring
  intro d L
  constructor
  · intro hd
    have hl := (hd.sub H).div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hc : Tendsto (fun _ : ℕ => 1/2 - d) atTop (𝓝 0) := by
      apply hl.congr'; filter_upwards [eventually_gt_atTop 1] with n hn
      have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
      dsimp only [Function.comp_apply]; field_simp [(log_pos hn').ne']; ring
    have e := tendsto_const_nhds_iff.mp hc
    have ed : d = 1/2 := by linarith
    exact ⟨ed, tendsto_nhds_unique (ed ▸ hd) H⟩
  · rintro ⟨rfl, rfl⟩; exact H

end Real
