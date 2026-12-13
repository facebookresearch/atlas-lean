/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Unit peaks at prescribed sites

A pointwise-null sequence of continuous functions can take the value one at prescribed sites
precisely when the range is a countable intersection of open sets and no site repeats
infinitely often. In that case one can arrange pointwise eventual vanishing.
-/

public section

open Set Filter Metric
open scoped Topology NNReal

namespace MathlibExt.PeakSites

variable {X : Type*} [MetricSpace X]

private lemma necessary {u : ℕ → X} {f : ℕ → X → ℝ} (hc : ∀ n, Continuous (f n))
    (hp : ∀ n, f n (u n) = 1) (hz : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    (∀ x, {n | u n = x}.Finite) ∧ IsGδ (range u) := by
  have late (x : X) : ∃ N, ∀ n ≥ N, f n x < 1/2 :=
    eventually_atTop.mp ((hz x).eventually_lt_const (by norm_num))
  constructor
  · intro x; obtain ⟨N, hN⟩ := late x
    apply (finite_Iio N).subset; intro n hn; change n < N; by_contra! hn'
    have e := hN n hn'; rw [← (show u n = x from hn), hp] at e; norm_num at e
  · let U (N : ℕ) := u '' Iio N ∪ ⋃ n ≥ N, {x | 1/2 < f n x}
    have eq : range u = ⋂ N, U N := by
      ext x; constructor
      · rintro ⟨n, rfl⟩; apply mem_iInter.mpr; intro N
        by_cases h : n < N
        · exact Or.inl ⟨n, h, rfl⟩
        · exact Or.inr (mem_iUnion₂.mpr ⟨n, le_of_not_gt h, by simpa [hp] using (by norm_num :
              (1/2 : ℝ) < 1)⟩)
      · intro hx; obtain ⟨N, hN⟩ := late x
        rcases mem_iInter.mp hx N with ⟨n, _, rfl⟩ | h
        · exact mem_range_self _
        · obtain ⟨n, hn, e⟩ := mem_iUnion₂.mp h; exact ((hN n hn).not_gt e).elim
    rw [eq]; apply IsGδ.iInter; intro N
    exact ((finite_Iio N).image u).isGδ.union ((isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦
      isOpen_lt continuous_const (hc n)).isGδ)

private lemma tent_lip (K : ℝ≥0) (s : X) :
    LipschitzWith K (fun x ↦ max 0 (1 - K * dist x s)) := by
  apply LipschitzWith.const_max
  apply LipschitzWith.of_le_add_mul; intro x y
  have ht := dist_triangle y x s
  rw [dist_comm y x] at ht
  linarith [mul_le_mul_of_nonneg_left ht K.coe_nonneg]

/-- **Prescribed unit peaks with pointwise eventual vanishing have a topological criterion.**
For a sequence of sites in a metric space, there are real Lipschitz functions valued in
$[0,1]$ taking value one at the corresponding sites and eventually zero at every fixed point
if and only if each site occurs only finitely often and the range is a $G_\delta$ set.
The Lipschitz constants may depend on the index.

Source: proved here. -/
theorem exists_lipschitz_peaks_iff (u : ℕ → X) :
    (∃ f : ℕ → X → ℝ, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) ∧
      (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧ (∀ n, f n (u n) = 1) ∧
      ∀ x, ∀ᶠ n in atTop, f n x = 0) ↔ (∀ x, {n | u n = x}.Finite) ∧ IsGδ (range u) := by
  constructor
  · rintro ⟨f, hL, _, hp, hz⟩
    exact necessary (fun n ↦ (hL n).choose_spec.continuous) hp
      (fun x ↦ tendsto_const_nhds.congr' ((hz x).mono fun _ e ↦ e.symm))
  rintro ⟨hfin, hG⟩
  obtain ⟨V, hV, hR⟩ := hG.eq_iInter_nat
  let A (n : ℕ) := u '' Iio n \ {u n}
  let U (n : ℕ) := (⋂ i ∈ Finset.range (n+1), V i) \ A n
  have balls (n : ℕ) : ∃ r > 0, ball (u n) r ⊆ U n := by
    have ho : IsOpen (U n) := (isOpen_biInter_finset fun i _ ↦ hV i).sdiff
      ((((finite_Iio n).image u).sdiff (t := {u n})).isClosed)
    apply isOpen_iff.mp ho
    refine ⟨mem_iInter₂.mpr (fun i _ ↦ ?_), fun h ↦ h.2 rfl⟩
    exact mem_iInter.mp (hR ▸ mem_range_self n : u n ∈ ⋂ i, V i) i
  choose r hr hb using balls
  let K (n : ℕ) : ℝ≥0 := ⟨(r n)⁻¹, (inv_pos.mpr (hr n)).le⟩
  let f (n : ℕ) (x : X) := max 0 (1 - K n * dist x (u n))
  refine ⟨f, fun n ↦ ⟨K n, tent_lip _ _⟩, fun n x ↦ ?_, fun n ↦ by simp [f], fun x ↦ ?_⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  · have outside : ∀ᶠ n in atTop, x ∉ U n := by
      by_cases hx : x ∈ range u
      · obtain ⟨j, rfl⟩ := hx
        obtain ⟨B, hB⟩ := (hfin (u j)).bddAbove
        filter_upwards [eventually_gt_atTop j, eventually_gt_atTop B] with n hj hn
        intro H; apply H.2; refine ⟨⟨j, hj, rfl⟩, ?_⟩
        intro e; exact hn.not_ge (hB (show n ∈ {i | u i = u j} from e.symm))
      · rw [hR, mem_iInter] at hx; push Not at hx
        obtain ⟨i, hi⟩ := hx
        filter_upwards [eventually_ge_atTop i] with n hn H
        exact hi (mem_iInter₂.mp H.1 i (Finset.mem_range.mpr (by omega)))
    filter_upwards [outside] with n hn
    have le : r n ≤ dist x (u n) := not_lt.mp (fun h ↦ hn (hb n (mem_ball.mpr h)))
    apply max_eq_left; apply sub_nonpos.mpr
    change 1 ≤ (r n)⁻¹ * dist x (u n)
    rw [inv_mul_eq_div, le_div_iff₀ (hr n)]; simpa using le

/-- **A countable range admits pointwise-null continuous peaks exactly under two conditions.**
Fix metric-space sites $u_n$. There exist continuous real functions $f_n$ that
converge pointwise to zero and satisfy $f_n(u_n)=1$ at every index if and only if the range
of the sites is a $G_\delta$ and every value of the sequence has finite multiplicity.

Source: proved here. -/
theorem exists_continuous_peaks_iff (u : ℕ → X) :
    (∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n, f n (u n) = 1) ∧
      ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ↔
      (∀ x, {n | u n = x}.Finite) ∧ IsGδ (range u) := by
  constructor
  · rintro ⟨f, hc, hp, hz⟩; exact necessary hc hp hz
  · intro h; obtain ⟨f, hL, _, hp, hz⟩ := (exists_lipschitz_peaks_iff u).2 h
    exact ⟨f, fun n ↦ (hL n).choose_spec.continuous, hp,
      fun x ↦ tendsto_const_nhds.congr' ((hz x).mono fun _ e ↦ e.symm)⟩

/-- **For one common slope, the distances to the peak sites characterize pointwise decay.**
Fix a sequence of sites $u_n$ in a metric space and $K\ge0$. Pointwise-null real
$K$-Lipschitz functions taking value one at $u_n$ exist exactly when, for every fixed $x$
and every $\varepsilon>0$, eventually $K d(x,u_n)>1-\varepsilon$.

Source: proved here. -/
theorem exists_fixed_slope_peaks_iff (u : ℕ → X) (K : ℝ≥0) :
    (∃ f : ℕ → X → ℝ, (∀ n, LipschitzWith K (f n)) ∧ (∀ n, f n (u n) = 1) ∧
      ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ↔
      ∀ x (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, 1 - ε < K * dist x (u n) := by
  constructor
  · rintro ⟨f, hL, hp, hz⟩ x ε hε
    filter_upwards [(hz x).eventually_lt_const hε] with n hn
    have h := (hL n).le_add_mul (u n) x
    rw [hp, dist_comm (u n) x] at h; linarith
  · intro h
    let f (n : ℕ) (x : X) := max 0 (1 - K * dist x (u n))
    refine ⟨f, fun n ↦ tent_lip K (u n), fun n ↦ by simp [f], fun x ↦ ?_⟩
    apply Metric.tendsto_nhds.mpr; intro ε hε
    filter_upwards [h x ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _ : 0 ≤ f n x)]
    exact max_lt hε (by linarith)

/-- **Every injective convergent sequence supports eventually vanishing Lipschitz peaks.**
Let $u_n$ be distinct sites tending to a point of a metric space. There are real Lipschitz
functions valued in $[0,1]$, with slopes allowed to vary, that take value one at $u_n$ and
are eventually zero at each fixed point.

Source: generalizes the existence problem posed in Jiří Lebl, *Basic Analysis I*, v6.3,
§6.1, Exercise 6.1.10(a), p. 233, https://www.jirka.org/ra/. The exercise allows the sites
and functions on the unit interval to be chosen; it does not require Lipschitz regularity. -/
theorem exists_peaks_of_injective_tendsto {u : ℕ → X} {a : X} (hi : Function.Injective u)
    (hu : Tendsto u atTop (𝓝 a)) :
    ∃ f : ℕ → X → ℝ, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) ∧
      (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧ (∀ n, f n (u n) = 1) ∧
      ∀ x, ∀ᶠ n in atTop, f n x = 0 := by
  apply (exists_lipschitz_peaks_iff u).mpr
  refine ⟨fun x ↦ (finite_singleton x).preimage hi.injOn, ?_⟩
  have hc := hu.isCompact_insert_range.isClosed.isGδ
  by_cases ha : a ∈ range u
  · simpa [insert_eq_of_mem ha] using hc
  · have e : range u = insert a (range u) ∩ ({a}ᶜ : Set X) := by ext; simp; grind
    rw [e]; exact hc.inter isOpen_compl_singleton.isGδ

end MathlibExt.PeakSites
