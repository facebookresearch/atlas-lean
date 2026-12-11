/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Selecting sparse powers for prescribed real coefficients

Inside the open unit interval in absolute value, arbitrarily large coefficients can be offset by
increasing the exponents. The exponents can be chosen once for every smaller closed interval.
-/

public section

open Filter Set Topology

namespace RealSeries

/-- **Choosing powers below prescribed term bounds.** Let $c_k$ be real numbers, $0\le r_k<1$,
and $u_k>0$, all indexed by $k\ge 0$. There exist strictly increasing positive integer exponents
$n_k$ with $2n_k\le n_{k+1}$ and $|c_k|r_k^{n_k}\le u_k$ for each $k$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6,
Exercise 2.6.14 (posed as an exercise), p. 111, asks for strictly increasing exponents giving
absolute convergence at a fixed radius below one. The variable radii, prescribed bounds and
doubling gaps are derived here. -/
theorem exists_doubling_exponents_le (c r u : ℕ → ℝ) (hr : ∀ k, r k ∈ Ico 0 1)
    (hu : ∀ k, 0 < u k) : ∃ n : ℕ → ℕ, 0 < n 0 ∧ StrictMono n ∧ (∀ k, 2 * n k ≤ n (k+1)) ∧
      ∀ k, |c k| * r k ^ n k ≤ u k := by
  have hsmall (k : ℕ) : ∀ᶠ j : ℕ in atTop, |c k| * r k ^ j ≤ u k := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (hr k).1 (hr k).2).const_mul |c k|
    exact (h.eventually_le_const (by simpa using hu k))
  choose N hN using fun k => eventually_atTop.mp (hsmall k)
  let n : ℕ → ℕ := Nat.rec (N 0 + 1) (fun k prev => max (N (k+1)) (2 * prev + 1))
  have hn0 : 0 < n 0 := Nat.succ_pos _
  have hstep (k : ℕ) : 2 * n k + 1 ≤ n (k+1) := le_max_right ..
  refine ⟨n, hn0, strictMono_nat_of_lt_succ (fun k => by have := hstep k; omega),
    fun k => by have := hstep k; omega, fun k => hN k _ ?_⟩
  cases k with
  | zero => exact Nat.le_succ _
  | succ k => exact le_max_left ..

/-- **One sparse power series for all radii below one.** For any real coefficients $c_k$ there
are strictly increasing positive exponents $n_k$, with $n_{k+1}\ge 2n_k$, such that for every
$0\le r<1$ the series $\sum_k c_k x^{n_k}$ is absolutely convergent at each $x\in[-r,r]$ and
its ordered partial sums converge uniformly there to its sum. Indices start at zero.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6,
Exercise 2.6.14 (posed as an exercise), p. 111, asks for absolute convergence on $[-r,r]$ for
fixed $0<r<1$; the simultaneous choice of doubling exponents and uniform convergence are derived
here. -/
theorem exists_doubling_exponents_uniformly_convergent (c : ℕ → ℝ) :
    ∃ n : ℕ → ℕ, 0 < n 0 ∧ StrictMono n ∧ (∀ k, 2 * n k ≤ n (k+1)) ∧
      ∀ r ∈ Ico (0 : ℝ) 1,
        (∀ x ∈ Icc (-r) r, Summable (fun k => |c k * x ^ n k|)) ∧
        TendstoUniformlyOn (fun N x => ∑ k ∈ Finset.range N, c k * x ^ n k)
          (fun x => ∑' k, c k * x ^ n k) atTop (Icc (-r) r) := by
  let R (k : ℕ) : ℝ := 1 - 1 / (k + 1)
  have hR (k : ℕ) : R k ∈ Ico 0 1 := by
    constructor
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))
    · exact sub_lt_self _ (by positivity)
  obtain ⟨n, hpos, hinc, hgap, hn⟩ := exists_doubling_exponents_le c R
    (fun k => (1 / 2 : ℝ) ^ k) hR (fun _ => by positivity)
  refine ⟨n, hpos, hinc, hgap, fun r hr => ?_⟩
  have hlim : Tendsto R atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have hmajor : ∀ᶠ k : ℕ in atTop, ∀ x ∈ Icc (-r) r, ‖c k * x ^ n k‖ ≤ (1 / 2 : ℝ) ^ k := by
    filter_upwards [hlim.eventually_const_lt hr.2] with k hk x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x)
      ((abs_le.mpr hx).trans hk.le) _) (abs_nonneg _)).trans (hn k)
  refine ⟨fun x hx => Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_,
    tendstoUniformlyOn_tsum_nat_eventually summable_geometric_two hmajor⟩
  exact hmajor.mono (fun _ hk => by simpa only [Real.norm_eq_abs, abs_abs] using hk x hx)

/-- **Absolute convergence by a choice of exponents at a fixed radius.** For real coefficients
$c_k$ and a radius $0<r<1$, there is a strictly increasing sequence of positive integer exponents
$n_k$ such that $\sum_{k\ge 0}c_k x^{n_k}$ converges absolutely for every $x\in[-r,r]$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6, Exercise 2.6.14, p. 111 (coefficient
indices shifted to start at zero). -/
theorem exists_strictMono_exponents_summable_abs_on_Icc (c : ℕ → ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∃ n : ℕ → ℕ, 0 < n 0 ∧ StrictMono n ∧
      ∀ x ∈ Icc (-r) r, Summable (fun k => |c k * x ^ n k|) := by
  obtain ⟨n, hpos, hmono, _, h⟩ := exists_doubling_exponents_uniformly_convergent c
  exact ⟨n, hpos, hmono, (h r ⟨hr.1.le, hr.2⟩).1⟩

/-- **Absolute convergence on the full closed unit interval.** For real coefficients $c_k$ and
any nonnegative integer exponents $n_k$, the series $\sum_k c_k x^{n_k}$ converges absolutely
for every $x\in[-1,1]$ if and only if $\sum_k |c_k|$ converges. Indices begin at zero and
$x^0=1$ also when $x=0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6,
Exercise 2.6.14 (posed as an exercise), p. 111, uses a radius strictly less than one; this
boundary criterion is derived here. -/
theorem summable_on_closed_unit_interval_iff (c : ℕ → ℝ) (n : ℕ → ℕ) :
    (∀ x ∈ Icc (-1 : ℝ) 1, Summable (fun k => |c k * x ^ n k|)) ↔
      Summable (fun k => |c k|) := by
  constructor
  · intro h
    simpa using h 1 (by simp)
  · intro h x hx
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ h
    intro k
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))

end RealSeries
