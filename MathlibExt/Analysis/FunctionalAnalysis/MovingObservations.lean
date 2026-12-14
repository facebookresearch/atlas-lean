/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moving linear observations of pointwise convergence

On a compact metric space, a sequence of linear observations carries every pointwise-null
sequence of real continuous functions to a norm-null sequence precisely when, from some index
on, it uses a fixed finite set of samples with bounded coefficients. No continuity of the
observations is assumed. In the absence of such a formula a counterexample can be localized
at a single point, even with the value at the point itself prescribed to be arbitrarily small.
-/

public section
noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace MathlibExt.MovingObservations

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A common finite sampling formula with bounded coefficients.**
For linear maps $T_n:C(X,\mathbb R)\to E$ on a topological space $X$ with real normed target $E$,
this means that a single finite set $S\subseteq X$ works for all sufficiently large $n$:
$T_nf=\sum_{x\in S} f(x)v_{n,x}$ for every $f$, and the norms of all the coefficient vectors
in those rows are bounded by one constant. Early rows are unrestricted.

Source: defined here. -/
@[expose] def HasFiniteSampling [TopologicalSpace X] (T : ℕ → C(X, ℝ) →ₗ[ℝ] E) : Prop :=
  ∃ (s : Finset X) (v : ℕ → s → E) (M : ℝ), 0 ≤ M ∧ ∀ᶠ n in atTop,
    (∀ i, ‖v n i‖ ≤ M) ∧ ∀ f, T n f = ∑ i : s, f i • v n i

variable [MetricSpace X]

private abbrev LocalBound (T : ℕ → C(X, ℝ) →ₗ[ℝ] E) (x : X) (r C : ℝ) (n : ℕ) :=
  ∀ f : C(X, ℝ), support ⇑f ⊆ ball x r → ‖T n f‖ ≤ C * |f x|

private lemma assemble [CompactSpace X] (T : ℕ → C(X, ℝ) →ₗ[ℝ] E)
    (h : ∀ x, ∃ r > 0, ∃ C ≥ 0, ∃ N : ℕ, ∀ n ≥ N, LocalBound T x r C n) : HasFiniteSampling T := by
  classical
  choose r hr C hC N bound using h
  obtain ⟨s, _, cover⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ ball x (r x))
    (fun x _ ↦ ball_mem_nhds x (hr x))
  let U (i : s) := ball (i : X) (r i)
  have hc : (univ : Set X) ⊆ ⋃ i : s, U i := by
    intro x hx; obtain ⟨y, hy, mem⟩ := mem_iUnion₂.mp (cover hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, mem⟩
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U (fun _ ↦ isOpen_ball) hc
  have sup (i : s) : support ⇑(p i) ⊆ U i := subset_closure.trans (hp i)
  have partition : (∑ i : s, p i) = (1 : C(X, ℝ)) := by
    ext x; rw [ContinuousMap.sum_apply]
    simpa [finsum_eq_sum_of_fintype] using p.sum_eq_one (mem_univ x)
  refine ⟨s, fun n i ↦ T n (p i), ∑ i : s, C i, Finset.sum_nonneg (fun i _ ↦ hC _), ?_⟩
  have ev : ∀ᶠ n in atTop, ∀ i : s, N i ≤ n := eventually_all.mpr fun i ↦ eventually_ge_atTop _
  filter_upwards [ev] with n hn
  constructor
  · intro i
    calc ‖T n (p i)‖ ≤ C i * |p i i| := bound _ _ (hn i) _ (sup i)
         _ ≤ C i := by
           rw [abs_of_nonneg (p.nonneg ..)]; exact mul_le_of_le_one_right (hC _) (p.le_one ..)
         _ ≤ _ := Finset.single_le_sum (f := fun j : s ↦ C j) (fun j _ ↦ hC _) (Finset.mem_univ i)
  · intro f
    have term (i : s) : T n (p i * f) = f i • T n (p i) := by
      let g := p i * f - f i • p i
      have sub : support ⇑g ⊆ U i := by
        intro x hx; apply sup i; contrapose hx; apply notMem_support.mpr
        change p i x * f x - f i * p i x = 0; simp [notMem_support.mp hx]
      have z : g i = 0 := by change p i i * f i - f i * p i i = 0; ring
      have q := bound _ _ (hn i) g sub
      rw [z, abs_zero, mul_zero, norm_le_zero_iff] at q
      simpa only [g, map_sub, map_smul, sub_eq_zero] using q
    calc T n f = T n ((∑ i : s, p i) * f) := by rw [partition, one_mul]
         _ = _ := by simp only [Finset.sum_mul, map_sum, term]

/-- **An unrepresentable sequence of observations has a witness near one point.**
Let $X$ be compact metric and $E$ a real normed space. If the real-linear observations
$T_n:C(X,\mathbb R)\to E$ have no common finite sampling formula with bounded coefficients
on any tail, there is $a\in X$ with the following property. For arbitrary positive radii
$r_j$, positive tolerances $t_j$ and lower bounds $L_j$ on indices, some strictly increasing
$n_j\ge L_j$ and continuous real functions $g_j$ satisfy: $g_j$ vanishes off the open
$r_j$-ball about $a$, $|g_j(a)|<t_j$, and $\|T_{n_j}g_j\|=1$ for every $j$.

Source: proved here. -/
theorem local_witness [CompactSpace X] (T : ℕ → C(X, ℝ) →ₗ[ℝ] E) (h : ¬ HasFiniteSampling T) :
    ∃ a : X, ∀ (r t : ℕ → ℝ), (∀ j, 0 < r j) → (∀ j, 0 < t j) → ∀ L : ℕ → ℕ,
      ∃ (φ : ℕ → ℕ) (g : ℕ → C(X, ℝ)), StrictMono φ ∧ ∀ j, L j ≤ φ j ∧
        support ⇑(g j) ⊆ ball a (r j) ∧ |g j a| < t j ∧ ‖T (φ j) (g j)‖ = 1 := by
  classical
  have bad : ¬ ∀ x, ∃ r > 0, ∃ C ≥ 0, ∃ N : ℕ, ∀ n ≥ N, LocalBound T x r C n :=
    fun hs ↦ h (assemble T hs)
  unfold LocalBound at bad; push Not at bad
  obtain ⟨a, ha⟩ := bad; refine ⟨a, fun r t hr ht L ↦ ?_⟩
  choose pick larg f supp huge using fun j N ↦ ha (r j) (hr j) (t j)⁻¹ (inv_nonneg.mpr (ht j).le) N
  let φ : ℕ → ℕ := Nat.rec (pick 0 (L 0)) fun j prev ↦ pick (j+1) (max (L (j+1)) (prev+1))
  let K : ℕ → ℕ := Nat.rec (L 0) fun j _ ↦ max (L (j+1)) (φ j+1)
  have eq (j : ℕ) : φ j = pick j (K j) := by cases j <;> rfl
  have hL (j : ℕ) : L j ≤ K j := by cases j with | zero => rfl | succ j => exact le_max_left ..
  refine ⟨φ, fun j ↦ ‖T (φ j) (f j (K j))‖⁻¹ • f j (K j), strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro j
    exact lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right ..).trans (larg (j+1) (K (j+1))))
  · intro j; dsimp only; rw [eq]; let v := f j (K j); let n := pick j (K j)
    have big : (t j)⁻¹ * |v a| < ‖T n v‖ := huge j (K j)
    have pos : 0 < ‖T n v‖ := (mul_nonneg (inv_nonneg.mpr (ht j).le) (abs_nonneg _)).trans_lt big
    refine ⟨(hL j).trans (larg ..), ?_, ?_, ?_⟩
    · intro x hx; apply supp j (K j); contrapose hx; apply notMem_support.mpr
      change ‖T n v‖⁻¹ * v x = 0; rw [show v x = 0 from notMem_support.mp hx, mul_zero]
    · change |‖T n v‖⁻¹ * v a| < t j
      rw [abs_mul, abs_of_pos (inv_pos.mpr pos), inv_mul_eq_div, div_lt_iff₀ pos]
      rwa [inv_mul_eq_div, div_lt_iff₀ (ht j), mul_comm] at big
    · change ‖T n (‖T n v‖⁻¹ • v)‖ = 1; rw [map_smul, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr pos.le), inv_mul_cancel₀ pos.ne']

private lemma restrict_sequence (T : ℕ → C(X, ℝ) →ₗ[ℝ] E)
    (good : ∀ f : ℕ → C(X, ℝ), (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
      Tendsto (fun n ↦ T n (f n)) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (g : ℕ → C(X, ℝ)) (hg : ∀ x, Tendsto (fun j ↦ g j x) atTop (𝓝 0)) :
    Tendsto (fun j ↦ T (φ j) (g j)) atTop (𝓝 0) := by
  classical
  let f := Function.extend φ g (fun _ ↦ 0)
  have feq (j : ℕ) : f (φ j) = g j := hφ.injective.extend_apply ..
  have hf (x : X) : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr; intro ε he
    obtain ⟨J, hj⟩ := Metric.tendsto_atTop.mp (hg x) ε he
    refine ⟨φ J, fun n hn ↦ ?_⟩; by_cases ex : ∃ j, φ j = n
    · obtain ⟨j, rfl⟩ := ex; rw [feq]; exact hj j (hφ.le_iff_le.mp hn)
    · simp [f, Function.extend_apply' _ _ _ ex, he]
  simpa only [Function.comp_def, feq] using (good f hf).comp hφ.tendsto_atTop

/-- **Preserving pointwise-null inputs is equivalent to bounded finite sampling on a tail.**
Let $X$ be a compact metric space, $E$ a real normed space and $T_n:C(X,\mathbb R)\to E$
real-linear, not assumed continuous. The outputs $T_nf_n$ converge in norm to zero for every
sequence of continuous functions tending pointwise to zero exactly when one finite set of
sampling sites represents all sufficiently late rows, with uniformly bounded vector coefficients.
There is no bound imposed on the input functions' uniform norms.

Source: proved here. -/
theorem pointwise_test_iff [CompactSpace X] (T : ℕ → C(X, ℝ) →ₗ[ℝ] E) :
    (∀ f : ℕ → C(X, ℝ), (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
      Tendsto (fun n ↦ T n (f n)) atTop (𝓝 0)) ↔ HasFiniteSampling T := by
  classical
  constructor
  · intro good; by_contra bad
    let t (j : ℕ) : ℝ := 1 / (j+1)
    have pos j : 0 < t j := by dsimp [t]; positivity
    have tz : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨a, wit⟩ := local_witness T bad
    obtain ⟨φ, g, mono, spec⟩ := wit t t pos pos (fun _ ↦ 0)
    have hg (x : X) : Tendsto (fun j ↦ g j x) atTop (𝓝 0) := by
      by_cases hx : x = a
      · subst x; apply tendsto_zero_iff_norm_tendsto_zero.mpr
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (spec j).2.2.1.le) tz
      · apply tendsto_const_nhds.congr'
        filter_upwards [tz.eventually_lt_const (dist_pos.mpr hx)] with j hj
        symm; apply notMem_support.mp; intro h
        exact hj.not_ge (mem_ball.mp ((spec j).2.1 h)).le
    have z := tendsto_zero_iff_norm_tendsto_zero.mp (restrict_sequence T good mono g hg)
    have one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [fun j ↦ (spec j).2.2.2] using z
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds one)
  · rintro ⟨s, v, M, hM, tail⟩ f hf
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun n ↦ ∑ i : s, |f n i| * M)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [tail] with n hn; rw [hn.2]
      apply (norm_sum_le ..).trans; apply Finset.sum_le_sum; intro i _
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hn.1 i) (abs_nonneg _)
    · simpa using tendsto_finsetSum Finset.univ
        (fun (i : s) _ ↦ (hf i).abs.mul_const M)

/-- **A weighted moving sample detects pointwise convergence only on finitely many active sites.**
On a compact metric space let $x_n$ be sampling sites and $w_n$ real weights. The values
$w_n f_n(x_n)$ tend to zero for every pointwise-null sequence of continuous real functions
exactly when the weights are bounded on a tail and, there, all sites with a nonzero weight
belong to one fixed finite set. Sites with zero weight need not satisfy any restriction.

Source: proved here. -/
theorem weighted_sample_iff [CompactSpace X] (x : ℕ → X) (w : ℕ → ℝ) :
    (∀ f : ℕ → C(X, ℝ), (∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 0)) →
      Tendsto (fun n ↦ w n * f n (x n)) atTop (𝓝 0)) ↔
    ∃ (s : Finset X) (M : ℝ), ∀ᶠ n in atTop, |w n| ≤ M ∧ (w n ≠ 0 → x n ∈ s) := by
  classical
  let T (n : ℕ) : C(X, ℝ) →ₗ[ℝ] ℝ := w n • (ContinuousMap.evalCLM ℝ (x n)).toLinearMap
  change (∀ f : ℕ → C(X, ℝ), _ → Tendsto (fun n ↦ T n (f n)) atTop (𝓝 0)) ↔ _
  rw [pointwise_test_iff]; constructor
  · rintro ⟨s, v, M, _, tail⟩; refine ⟨s, ∑ _ : s, M, ?_⟩
    filter_upwards [tail] with n hn
    constructor
    · have e : w n = ∑ i : s, v n i := by simpa [T] using hn.2 (1 : C(X, ℝ))
      rw [e, ← Real.norm_eq_abs]; exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ ↦ hn.1 i)
    · intro nz; by_contra miss
      obtain ⟨g, gz, go, _⟩ := exists_continuous_zero_one_of_isClosed s.finite_toSet.isClosed
        (isClosed_singleton (x := x n)) (disjoint_singleton_right.mpr miss)
      have e := hn.2 g
      have at_x : g (x n) = 1 := go (mem_singleton _)
      have at_s (i : s) : g i = 0 := gz i.property
      simp [T, at_x, at_s, nz] at e
  · rintro ⟨s, M, tail⟩
    let v (n : ℕ) (i : s) : ℝ := if x n = i then w n else 0
    refine ⟨s, v, max M 0, le_max_right .., ?_⟩
    filter_upwards [tail] with n hn
    constructor
    · intro i; by_cases e : x n = i <;> simp only [v, e, ↓reduceIte, Real.norm_eq_abs, abs_zero]
      · exact hn.1.trans (le_max_left ..)
      · exact le_max_right ..
    · intro f; by_cases h : w n = 0
      · simp [v, T, h]
      · let i : s := ⟨x n, hn.2 h⟩
        rw [Finset.sum_eq_single i]
        · change w n * f (x n) = f (x n) * (if x n = x n then w n else 0)
          simp [mul_comm]
        · intro j _ ne; have vj : x n ≠ (j : X) := fun e ↦ ne (Subtype.ext e.symm)
          simp [v, vj]
        · simp

end MathlibExt.MovingObservations
