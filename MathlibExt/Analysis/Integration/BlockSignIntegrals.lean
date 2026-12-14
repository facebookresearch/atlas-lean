/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # A sign test for improper integrals with unit-block multipliers -/

public section

open Set Finset Filter MeasureTheory
open scoped Topology

namespace intervalIntegral

private abbrev LocInt (f : ℝ → ℝ) := ∀ R ≥ 0, IntervalIntegrable f volume 0 R
private noncomputable abbrev mass (f : ℝ → ℝ) (n : ℕ) := ∫ x in (n : ℝ)..(n + 1), f x
private noncomputable abbrev signOf (f : ℝ → ℝ) (n : ℕ) : ℝ := if mass f n < 0 then -1 else 1
private noncomputable abbrev weight (f : ℝ → ℝ) (c : ℕ → ℝ) (x : ℝ) := c (⌈x⌉₊ - 1) * f x
private noncomputable abbrev prim (f : ℝ → ℝ) (c : ℕ → ℝ) (r : ℝ) := ∫ x in 0..r, weight f c x
private abbrev Small (f : ℝ → ℝ) := ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
  ∀ r ∈ Icc (n : ℝ) (n + 1), |∫ x in (n : ℝ)..r, f x| < ε

private lemma one_block {f : ℝ → ℝ} (hf : LocInt f) (c : ℕ → ℝ) {n : ℕ} {r : ℝ}
    (hr : r ∈ Icc (n : ℝ) (n + 1)) : IntervalIntegrable (weight f c) volume n r ∧
    (∫ x in (n : ℝ)..r, weight f c x) = c n * ∫ x in (n : ℝ)..r, f x := by
  have h0 := (Nat.cast_nonneg n (α := ℝ)).trans hr.1
  have hi : IntervalIntegrable f volume n r := (hf r h0).mono_set (by
    rw [uIcc_of_le hr.1, uIcc_of_le h0]; exact Icc_subset_Icc_left (Nat.cast_nonneg n))
  have he : EqOn (weight f c) (fun x => c n * f x) (uIoc (n : ℝ) r) := by
    intro x hx; rw [uIoc_of_le hr.1] at hx
    have hn : ⌈x⌉₊ = n + 1 := (Nat.ceil_eq_iff (by omega)).mpr (by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; exact ⟨hx.1, hx.2.trans hr.2⟩)
    simp only [weight, hn, Nat.add_sub_cancel]
  refine ⟨IntervalIntegrable.congr he.symm (hi.const_mul _), ?_⟩
  rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ hx => he hx)

private lemma integer_cut {f : ℝ → ℝ} (hf : LocInt f) (c : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (weight f c) volume 0 n ∧ prim f c n = ∑ k ∈ range n, c k * mass f k := by
  induction n with
  | zero => simp [prim]
  | succ n ih =>
    have h := one_block hf c (n := n) (r := (n : ℝ) + 1) ⟨by linarith, le_rfl⟩
    rw [Nat.cast_succ]; refine ⟨ih.1.trans h.1, ?_⟩
    change (∫ x in 0..(↑n + 1), weight f c x) = _
    rw [← integral_add_adjacent_intervals ih.1 h.1, sum_range_succ, ← ih.2, h.2]

private lemma split_cut {f : ℝ → ℝ} (hf : LocInt f) (c : ℕ → ℝ) {n : ℕ} {r : ℝ}
    (hr : r ∈ Icc (n : ℝ) (n + 1)) :
    prim f c r = prim f c n + c n * ∫ x in (n : ℝ)..r, f x := by
  have h := one_block hf c hr
  rw [← h.2]; exact (integral_add_adjacent_intervals (integer_cut hf c n).1 h.1).symm

private lemma unit_sign (f : ℝ → ℝ) (n : ℕ) : |signOf f n| = 1 := by unfold signOf; split <;> simp

private lemma conditions_of_test {f : ℝ → ℝ} (hf : LocInt f) {L : ℝ}
    (H : Tendsto (prim f (signOf f)) atTop (𝓝 L)) : Summable (fun n => |mass f n|) ∧ Small f := by
  have he (k : ℕ) : signOf f k * mass f k = |mass f k| := by
    unfold signOf; split_ifs with hk <;> simp [abs_of_neg, abs_of_nonneg, hk, le_of_not_gt]
  constructor
  · apply HasSum.summable (a := L); rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => abs_nonneg _)]
    simpa only [Function.comp_def, (integer_cut hf (signOf f) _).2, he] using
      H.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  · intro ε hε
    obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp H (ε/2) (by positivity))
    obtain ⟨N,hN⟩ := exists_nat_ge A
    filter_upwards [eventually_ge_atTop N] with n hn
    have han : A ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    intro r hr
    have h := dist_triangle (prim f (signOf f) r) L (prim f (signOf f) n)
    have h' := hA r (han.trans hr.1); have h'' := hA n han
    rw [dist_comm L] at h
    rw [Real.dist_eq, split_cut hf (signOf f) hr, add_sub_cancel_left, abs_mul, unit_sign,
      one_mul] at h
    rw [← split_cut hf (signOf f) hr] at h
    linarith

private lemma uniform_of_conditions {f : ℝ → ℝ} (hf : LocInt f)
    (hs : Summable (fun n => |mass f n|)) (hb : Small f) :
    TendstoUniformlyOn (fun r c => prim f c r) (fun c => ∑' n, c n * mass f n) atTop
      {c : ℕ → ℝ | ∀ n, |c n| ≤ 1} := by
  have hu := tendstoUniformlyOn_tsum_nat (f := fun n (c : ℕ → ℝ) => c n * mass f n)
    (s := {c | ∀ n, |c n| ≤ 1}) hs (fun n c hc => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hc n))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have h₁ := tendsto_nat_floor_atTop (α := ℝ) |>.eventually (Metric.tendstoUniformlyOn_iff.mp hu
    (ε/2) (by positivity))
  have h₂ := (tendsto_nat_floor_atTop (α := ℝ)).eventually (hb (ε/2) (by positivity))
  filter_upwards [h₁, h₂, eventually_ge_atTop (0 : ℝ)] with r hr₁ hr₂ hr₀
  let n := ⌊r⌋₊
  have hr : r ∈ Icc (n : ℝ) (n + 1) := ⟨Nat.floor_le hr₀, (Nat.lt_floor_add_one r).le⟩
  intro c hc
  have h := hr₁ c hc
  have hsmall := hr₂ r hr
  have hdist : dist (prim f c n) (prim f c r) ≤ |∫ x in (n : ℝ)..r, f x| := by
    rw [dist_comm, Real.dist_eq, split_cut hf c hr, add_sub_cancel_left, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc n)
  apply (dist_triangle _ (prim f c n) _).trans_lt
  rw [(integer_cut hf c n).2] at *; linarith

/-- **Uniform convergence of improper integrals with unit-block multipliers.** Let $f$ be real
and integrable on every $[0,R]$, and write $m_n=\int_n^{n+1}f$ for $n\ge0$. For a sequence
$|c_n|\le1$, multiply $f$ by $c_n$ on $(n,n+1]$. The integrals from zero to $R$ of these
products tend to $\sum_{n\ge0}c_n m_n$ as $R\to\infty$, uniformly in $c$, if and only if
$\sum_{n\ge0}|m_n|<\infty$ and, for every $\varepsilon>0$, all sufficiently large $n$ satisfy
$|\int_n^r f|<\varepsilon$ for every $n\le r\le n+1$.

Source: proved here. -/
theorem block_multiplier_uniform_iff {f : ℝ → ℝ} (hf : ∀ R ≥ 0, IntervalIntegrable f volume 0 R) :
    let m (n : ℕ) := ∫ x in (n : ℝ)..(n + 1), f x
    TendstoUniformlyOn (fun R (c : ℕ → ℝ) => ∫ x in 0..R, c (⌈x⌉₊ - 1) * f x)
      (fun c => ∑' n, c n * m n) atTop {c | ∀ n, |c n| ≤ 1} ↔
      Summable (fun n => |m n|) ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ r ∈ Icc (n : ℝ) (n + 1), |∫ x in (n : ℝ)..r, f x| < ε := by
  intro m; constructor
  · intro H
    exact conditions_of_test hf (H.tendsto_at (x := signOf f) (fun n => (unit_sign f n).le))
  · rintro ⟨hs,hb⟩; exact uniform_of_conditions hf hs hb

/-- **One sign choice tests all unit-block multipliers of an improper integral.** Let $f$ be real
and integrable on every $[0,R]$, and set $m_n=\int_n^{n+1}f$. A sequence $c$ weights $f$ by
$c_n$ on $(n,n+1]$ for $n\ge0$. The weighted integral from zero to $R$ has a finite limit as
$R\to\infty$ for every real sequence $|c_n|\le1$ if and only if it has a finite limit for
the single choice $c_n=-1$ when $m_n<0$ and $c_n=1$ otherwise, including when $m_n=0$.

Source: proved here. -/
theorem block_multiplier_convergence_iff_sign {f : ℝ → ℝ}
    (hf : ∀ R ≥ 0, IntervalIntegrable f volume 0 R) :
    let m (n : ℕ) := ∫ t in (n : ℝ)..(n + 1), f t
    let s (n : ℕ) : ℝ := if m n < 0 then -1 else 1
    (∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) → ∃ L, Tendsto
      (fun R => ∫ x in 0..R, c (⌈x⌉₊ - 1) * f x) atTop (𝓝 L)) ↔
    ∃ L, Tendsto (fun R => ∫ x in 0..R, s (⌈x⌉₊ - 1) * f x) atTop (𝓝 L) := by
  intro m s
  change (∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) → ∃ L, Tendsto (prim f c) atTop (𝓝 L)) ↔
    ∃ L, Tendsto (prim f (signOf f)) atTop (𝓝 L)
  constructor
  · exact fun H => H _ fun n => (unit_sign f n).le
  · rintro ⟨L,hL⟩ c hc
    obtain ⟨hs,hb⟩ := conditions_of_test hf hL
    exact ⟨_, (uniform_of_conditions hf hs hb).tendsto_at hc⟩

end intervalIntegral
