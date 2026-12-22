/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

/-!
# Uniform convergence of distribution functions at jumps

Open and closed rays must be distinguished at atoms. A finite mesh in probability levels
works even when many levels have the same quantile.
-/

public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace MathlibExt.HalfLineConvergence

private lemma grid_between {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a + 1 / N < b) : ∃ j : ℕ, 0 < j ∧ j < N ∧ a < (j : ℝ) / N ∧ (j : ℝ) / N < b := by
  have H : (0 : ℝ) < N := by exact_mod_cast hN
  let j := ⌊a * N⌋₊ + 1
  have lo : a < (j : ℝ) / N := by
    rw [lt_div_iff₀ H]; simpa [j] using Nat.lt_floor_add_one (a * N)
  have hi : (j : ℝ) / N < b := by
    rw [div_lt_iff₀ H]
    have hh := (div_lt_iff₀ H).mp (show 1 / (N : ℝ) < b - a by linarith)
    dsimp [j]; push_cast; linarith [Nat.floor_le (mul_nonneg ha H.le)]
  have jlt : (j : ℝ) < N := by simpa using (div_lt_iff₀ H).mp (hi.trans_le hb)
  exact ⟨j, Nat.succ_pos _, by exact_mod_cast jlt, lo, hi⟩

/-- **Tests on both sides of finitely many quantiles bound the uniform CDF error.**
For real probability laws $\mu,\nu$, let $F_\mu,F_\nu$ be their distribution functions and
$Q_\mu$ the lower quantile. Fix $N\ge1$ and $e\ge0$. At each level $p=j/N$, $0<j<N$, put
$q=Q_\mu(p)$. Suppose $F_\nu(q)\ge p-e$ and $\nu((-\infty,q))\le p+e$. Then
$|F_\nu(x)-F_\mu(x)|\le e+1/N$ for every real $x$. No continuity of either CDF is required.

Source: proved here. -/
theorem cdf_error_le_of_quantile_grid (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N) {e : ℝ} (he : 0 ≤ e)
    (test : ∀ j : ℕ, 0 < j → j < N → let p := (j : ℝ) / N; let q := cdfQuantile μ p
      p - e ≤ cdf ν q ∧ ν.real (Iio q) ≤ p + e) (x : ℝ) :
    |ν.real (Iic x) - μ.real (Iic x)| ≤ e + 1 / N := by
  simp only [← cdf_eq_real]
  have H : (0 : ℝ) < N := by exact_mod_cast hN
  have level {j : ℕ} (hj : 0 < j) (hjN : j < N) : (j : ℝ) / N ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by exact_mod_cast hj) H, ?_⟩
    rw [div_lt_one H]; exact_mod_cast hjN
  rw [abs_le]; constructor
  · by_contra! bad
    obtain ⟨j, hj, hjN, lo, hi⟩ := grid_between hN (add_nonneg (cdf_nonneg ν x) he)
      (cdf_le_one μ x) (show cdf ν x + e + 1 / N < cdf μ x by linarith)
    have hx := (cdfQuantile_le_iff μ (level hj hjN)).mpr hi.le
    have hh := (test j hj hjN).1.trans (monotone_cdf ν hx)
    linarith
  · by_contra! bad
    obtain ⟨j, hj, hjN, lo, hi⟩ := grid_between hN (cdf_nonneg μ x)
      (show cdf ν x - e ≤ 1 by linarith [cdf_le_one ν x])
      (show cdf μ x + 1 / N < cdf ν x - e by linarith)
    have hx : x < cdfQuantile μ (j / N : ℝ) :=
      lt_of_not_ge fun h ↦ lo.not_ge ((cdfQuantile_le_iff μ (level hj hjN)).mp h)
    have hh := (measureReal_mono (μ := ν) (Iic_subset_Iio.mpr hx)).trans (test j hj hjN).2
    rw [← cdf_eq_real] at hh; linarith

private lemma left_ray (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iio x) = leftLim (cdf μ) x := by
  have h := StieltjesFunction.measure_Iio (cdf μ) (tendsto_cdf_atBot μ) x
  rw [measure_cdf, sub_zero] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal]
  exact ge_of_tendsto ((monotone_cdf μ).tendsto_leftLim x) (.of_forall (cdf_nonneg μ))

private lemma split_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iio x) + μ.real {x} = cdf μ x := by
  rw [cdf_eq_real, ← measureReal_union (disjoint_singleton_right.mpr (lt_irrefl x))
    (measurableSet_singleton x), Iio_union_right]

/-- **Convergence on all open and closed left rays characterizes uniform CDF convergence.**
Fix a family of real probability laws, a proposed limit law $\mu$, and an index filter.
Uniform convergence to the CDF of $\mu$ on the whole line is equivalent to convergence of
the masses of $(-\infty,x)$ and $(-\infty,x]$ to their respective $\mu$-masses at every $x$.

Source: proved here. -/
theorem uniform_cdf_iff_ray_limits {ι : Type*} {l : Filter ι} (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    TendstoUniformly (fun i x ↦ cdf (ν i) x) (cdf μ) l ↔
      ∀ x : ℝ, Tendsto (fun i ↦ (ν i).real (Iio x)) l (𝓝 (μ.real (Iio x))) ∧
        Tendsto (fun i ↦ (ν i).real (Iic x)) l (𝓝 (μ.real (Iic x))) := by
  constructor
  · intro U x
    have right := U.tendsto_at x
    refine ⟨Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_), by simpa only [cdf_eq_real] using right⟩
    filter_upwards [Metric.tendstoUniformly_iff.mp U (ε/2) (half_pos hε)] with i hi
    rw [dist_comm, Real.dist_eq, left_ray, left_ray]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact le_of_tendsto (((monotone_cdf μ).tendsto_leftLim x).sub
      ((monotone_cdf (ν i)).tendsto_leftLim x)).abs (.of_forall (fun y ↦ (hi y).le))
  · intro rays; rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    let N := n+1
    have hN : 0 < N := Nat.succ_pos _
    have H : (0 : ℝ) < N := by exact_mod_cast hN
    have small : 1 / (N : ℝ) < ε/2 := by simpa [N] using hn
    have grid (j : ℕ) (hj : j ∈ Finset.Ioo 0 N) := by
      let p := (j : ℝ) / N
      let q := cdfQuantile μ p
      obtain ⟨h0, h1⟩ := Finset.mem_Ioo.mp hj
      have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by exact_mod_cast h0) H,
        (div_lt_one H).mpr (by exact_mod_cast h1)⟩
      have left : μ.real (Iio q) ≤ p := by
        rw [left_ray]; apply le_of_tendsto ((monotone_cdf μ).tendsto_leftLim q)
        filter_upwards [self_mem_nhdsWithin (s := Iio q)] with t ht
        exact le_of_lt (lt_of_not_ge fun h ↦ ht.not_ge ((cdfQuantile_le_iff μ hp).mpr h))
      have right := cdfQuantile_mem μ hp
      have R : Tendsto (fun i ↦ cdf (ν i) q) l (𝓝 (cdf μ q)) := by
        simpa only [cdf_eq_real] using (rays q).2
      exact ((R.eventually_const_lt (show p-ε/2 < cdf μ q by dsimp [q]; linarith)).and
        ((rays q).1.eventually_lt_const (show μ.real (Iio q) < p+ε/2 by linarith)))
    filter_upwards [(Finset.eventually_all _).mpr grid] with i hi x
    rw [dist_comm, Real.dist_eq, cdf_eq_real, cdf_eq_real]
    apply lt_of_le_of_lt (cdf_error_le_of_quantile_grid μ (ν i) hN (half_pos hε).le ?_ x)
      (by linarith)
    intro j h0 h1; have h := hi j (Finset.mem_Ioo.mpr ⟨h0,h1⟩); exact ⟨h.1.le, h.2.le⟩

/-- **Under weak convergence, matching the masses at the limit atoms is equivalent to uniformity.**
Suppose real probability laws $\nu_i$ converge weakly to $\mu$ along a filter. Their CDFs
converge uniformly on the real line if and only if $\nu_i(\{x\})\to\mu(\{x\})$ at every
point $x$ with $\mu(\{x\})>0$. The mass is tested at the point itself, not in a neighborhood.

Source: proved here. -/
theorem uniform_cdf_iff_atom_limits_of_weak {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hw : Tendsto ν l (𝓝 μ)) :
    TendstoUniformly (fun i x ↦ cdf (ν i) x) (cdf μ) l ↔
      ∀ x : ℝ, 0 < (μ : Measure ℝ).real {x} →
        Tendsto (fun i ↦ (ν i : Measure ℝ).real {x}) l (𝓝 ((μ : Measure ℝ).real {x})) := by
  rw [uniform_cdf_iff_ray_limits]
  have split (m : ProbabilityMeasure ℝ) (x : ℝ) := split_atom (m : Measure ℝ) x
  simp only [cdf_eq_real] at split
  constructor
  · intro rays x _
    have e (m : ProbabilityMeasure ℝ) : (m : Measure ℝ).real {x} =
        (m : Measure ℝ).real (Iic x) - (m : Measure ℝ).real (Iio x) := by linarith [split m x]
    simpa only [e] using (rays x).2.sub (rays x).1
  · intro atoms
    have upper {s : Set ℝ} (hs : IsClosed s) {b : ℝ} (hb : (μ : Measure ℝ).real s < b) :
        ∀ᶠ i in l, (ν i : Measure ℝ).real s < b := by
      have h : (μ : Measure ℝ) s < ENNReal.ofReal b := by
        rw [← ofReal_measureReal]; exact (ENNReal.ofReal_lt_ofReal_iff
          (measureReal_nonneg.trans_lt hb)).mpr hb
      filter_upwards [eventually_lt_of_limsup_lt
        ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hs).trans_lt h)] with i hi
      exact ENNReal.toReal_lt_of_lt_ofReal hi
    have lower {s : Set ℝ} (hs : IsOpen s) {a : ℝ} (ha : a < (μ : Measure ℝ).real s) :
        ∀ᶠ i in l, a < (ν i : Measure ℝ).real s := by
      by_cases ha0 : 0 ≤ a
      · have h : ENNReal.ofReal a < (μ : Measure ℝ) s := by
          rw [← ofReal_measureReal]; exact (ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt ha)).mpr ha
        filter_upwards [eventually_lt_of_lt_liminf
          (h.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hs))] with i hi
        simpa only [ENNReal.toReal_ofReal ha0, measureReal_def] using
          (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hi
      · exact .of_forall fun i ↦ (lt_of_not_ge ha0).trans_le measureReal_nonneg
    intro x
    have atom : Tendsto (fun i ↦ (ν i : Measure ℝ).real {x}) l (𝓝 ((μ : Measure ℝ).real {x})) := by
      by_cases h : 0 < (μ : Measure ℝ).real {x}
      · exact atoms x h
      · apply tendsto_order.mpr
        exact ⟨fun a ha ↦ .of_forall fun _ ↦ (ha.trans_le (le_of_not_gt h)).trans_le
          measureReal_nonneg, fun _ hb ↦ upper isClosed_singleton hb⟩
    refine ⟨tendsto_order.mpr ⟨fun _ ha ↦ lower isOpen_Iio ha, ?_⟩,
      tendsto_order.mpr ⟨?_, fun _ hb ↦ upper isClosed_Iic hb⟩⟩
    · intro b hb
      let e := (b - (μ : Measure ℝ).real (Iio x)) / 2
      have he : 0 < e := half_pos (sub_pos.mpr hb)
      filter_upwards [upper isClosed_Iic (lt_add_of_pos_right ((μ : Measure ℝ).real (Iic x)) he),
        atom.eventually_const_lt (sub_lt_self _ he)] with i h₁ h₂
      dsimp [e] at h₁ h₂; linarith [split μ x, split (ν i) x]
    · intro a ha
      let e := ((μ : Measure ℝ).real (Iic x) - a) / 2
      have he : 0 < e := half_pos (sub_pos.mpr ha)
      filter_upwards [lower isOpen_Iio (sub_lt_self ((μ : Measure ℝ).real (Iio x)) he),
        atom.eventually_const_lt (sub_lt_self _ he)] with i h₁ h₂
      dsimp [e] at h₁ h₂; linarith [split μ x, split (ν i) x]

end MathlibExt.HalfLineConvergence
