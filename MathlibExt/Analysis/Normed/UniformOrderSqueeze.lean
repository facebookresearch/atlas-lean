/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# A uniform squeeze test for normal cones

Use $x\le_P y$ to mean that $y-x$ belongs to a convex cone $P$. A normality bound prevents
large positive summands from nearly cancelling. Without one, even a sequence of constant
functions can violate the uniform squeeze principle.
-/

public section

open Filter Set NormedSpace
open scoped Topology

namespace MathlibExt.OrderSqueeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A normality bound for a cone in a normed space.**
A convex cone $P$ in a real normed space has a normality bound if some finite $K\ge0$
satisfies $\|u\|\le K\|u+v\|$ for all $u,v\in P$.

Source: defined here. -/
@[expose] def HasNormalBound (P : ConvexCone ℝ E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ P, ∀ v ∈ P, ‖u‖ ≤ K * ‖u + v‖

/-- **Failure of cone normality gives unit vectors with arbitrarily small positive majorants.**
A convex cone $P$ in a real normed space lacks a normality bound exactly when, for every
$\varepsilon>0$, there are $u,v\in P$ satisfying $\|u\|=1$ and $\|u+v\|<\varepsilon$.

Source: proved here. -/
theorem not_normal_iff_cancellation (P : ConvexCone ℝ E) :
    ¬ HasNormalBound P ↔ ∀ ε : ℝ, 0 < ε → ∃ u ∈ P, ∃ v ∈ P, ‖u‖ = 1 ∧ ‖u + v‖ < ε := by
  constructor
  · intro bad ε hε
    have neg : ¬∀ u ∈ P, ∀ v ∈ P, ‖u‖ ≤ ε⁻¹ * ‖u + v‖ := fun h ↦ bad ⟨_, (inv_pos.mpr hε).le, h⟩
    push Not at neg
    obtain ⟨u, hu, v, hv, h⟩ := neg
    have pos : 0 < ‖u‖ := (mul_nonneg (inv_pos.mpr hε).le (norm_nonneg _)).trans_lt h
    refine ⟨‖u‖⁻¹ • u, P.smul_mem (inv_pos.mpr pos) hu, ‖u‖⁻¹ • v,
      P.smul_mem (inv_pos.mpr pos) hv, norm_normalize (norm_pos_iff.mp pos), ?_⟩
    rwa [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
      inv_mul_lt_iff₀ pos, mul_comm, ← inv_mul_lt_iff₀ hε]
  · rintro small ⟨K, hK, h⟩
    obtain ⟨u, hu, v, hv, hn, he⟩ := small (K+1)⁻¹ (by positivity)
    have h₁ := h u hu v hv
    have h₂ := (lt_div_iff₀ (show 0 < K+1 by positivity)).mp
      (show ‖u+v‖ < 1/(K+1) by simpa using he)
    linarith [norm_nonneg (u+v)]

/-- **The uniform squeeze principle on a nonempty domain characterizes normality.**
Let $P$ be a convex cone in a real normed space and $X$ any nonempty set. Having a normality
bound is equivalent to the following property: whenever $f_n,g_n,h_n:X\to E$ satisfy
$g_n-f_n,h_n-g_n\in P$ pointwise and $f_n,h_n$ converge uniformly to the same map, $g_n$
also converges uniformly to that map.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.8, p. 233,
https://www.jirka.org/ra/, poses the scalar squeeze implication on a closed interval.
The cone criterion, arbitrary nonempty domain and converse are proved here. -/
theorem normal_iff_uniform_squeeze (P : ConvexCone ℝ E) (X : Type*) [Nonempty X] :
    HasNormalBound P ↔ ∀ (f g h : ℕ → X → E) (L : X → E),
      (∀ n x, g n x - f n x ∈ P ∧ h n x - g n x ∈ P) →
      TendstoUniformly f L atTop → TendstoUniformly h L atTop → TendstoUniformly g L atTop := by
  constructor
  · rintro ⟨K, hK, bound⟩ f g h L ord hf hh
    apply Metric.tendstoUniformly_iff.mpr; intro ε hε
    let δ := ε / (2*K+1)
    have hd : 0 < δ := div_pos hε (by positivity)
    filter_upwards [Metric.tendstoUniformly_iff.mp hf δ hd,
      Metric.tendstoUniformly_iff.mp hh δ hd] with n hn hm x
    have b := bound _ (ord n x).1 _ (ord n x).2
    rw [show g n x - f n x + (h n x - g n x) = h n x - f n x by abel] at b
    have D : dist (h n x) (f n x) ≤ 2*δ := by
      linarith [dist_triangle (h n x) (L x) (f n x), hn x, hm x, dist_comm (h n x) (L x)]
    have B : dist (f n x) (g n x) ≤ K * (2*δ) := by
      rw [dist_eq_norm] at D
      rw [dist_comm, dist_eq_norm]; exact b.trans (mul_le_mul_of_nonneg_left D hK)
    have iden : δ*(2*K+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [dist_triangle (L x) (f n x) (g n x), hn x]
  · intro squeeze; by_contra bad
    have w (n : ℕ) := (not_normal_iff_cancellation P).mp bad ((1/2 : ℝ)^n) (by positivity)
    choose u hu v hv normu small using w
    have ht : Tendsto (fun n ↦ ‖u n + v n‖) atTop (𝓝 0) := squeeze_zero
      (fun n ↦ norm_nonneg _) (fun n ↦ (small n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have H := squeeze 0 (fun n _ ↦ u n) (fun n _ ↦ u n + v n) 0
      (fun n x ↦ by simpa using And.intro (hu n) (hv n)) tendsto_const_nhds.tendstoUniformly_const
      (tendsto_zero_iff_norm_tendsto_zero.mpr ht).tendstoUniformly_const
    let x : X := Classical.choice inferInstance
    have contra := ((H.tendsto_at x).norm)
    simp only [Pi.zero_apply, norm_zero, normu] at contra
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds contra)

/-- **Absolute summability transfers to positive summands exactly for normal cones.**
A convex cone $P$ in a real normed space admits a normality bound exactly when the following
holds: for every pair of sequences $u_n,v_n\in P$, if $\sum_n\|u_n+v_n\|$ converges, then
$\sum_n\|u_n\|$ converges.

Source: proved here. -/
theorem normal_iff_summable_norms (P : ConvexCone ℝ E) :
    HasNormalBound P ↔ ∀ u v : ℕ → E, (∀ n, u n ∈ P ∧ v n ∈ P) →
      Summable (fun n ↦ ‖u n + v n‖) → Summable (fun n ↦ ‖u n‖) := by
  constructor
  · rintro ⟨K, _, hK⟩ u v h hs
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hK _ (h n).1 _ (h n).2)
      (hs.mul_left K)
  · intro H; by_contra bad
    have w (n : ℕ) := (not_normal_iff_cancellation P).mp bad ((1/2 : ℝ)^n) (by positivity)
    choose u hu v hv hn hs using w
    have h := H u v (fun n ↦ ⟨hu n, hv n⟩) (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hs n).le) summable_geometric_two)
    simp only [hn, summable_const_iff] at h; exact one_ne_zero h

/-- **For a closed cone in a Banach space, bounded order intervals characterize normality.**
Suppose $P$ is a closed convex cone containing zero in a real Banach space. There is a
normality bound for $P$ if and only if, for every $y\in P$, the interval
$\{x:x\in P,\ y-x\in P\}$ is norm bounded.

Source: proved here. -/
theorem normal_iff_bounded_intervals [CompleteSpace E] (P : ConvexCone ℝ E)
    (closed : IsClosed (P : Set E)) (zero : P.Pointed) :
    HasNormalBound P ↔ ∀ y ∈ P, Bornology.IsBounded {x | x ∈ P ∧ y-x ∈ P} := by
  constructor
  · rintro ⟨K, _, bound⟩ y _
    apply isBounded_iff_forall_norm_le.mpr; refine ⟨K*‖y‖, fun x hx ↦ ?_⟩
    simpa only [add_sub_cancel] using bound x hx.1 (y-x) hx.2
  · intro bounded; by_contra bad
    let r (n : ℕ) := (n : ℝ)+1
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have w (n : ℕ) := (not_normal_iff_cancellation P).mp bad ((1/2 : ℝ)^n / r n) (by positivity)
    choose u hu v hv normu small using w
    let f (n : ℕ) := r n • (u n + v n)
    have hf (n : ℕ) : f n ∈ P := P.smul_mem (hr n) (P.add_mem (hu n) (hv n))
    have hs : Summable f := summable_geometric_two.of_norm_bounded (fun n ↦ by
      change ‖r n • (u n + v n)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr n)]
      linarith [(lt_div_iff₀ (hr n)).mp (small n)])
    let Q := P.toPointedCone zero
    have hy : (∑' n, f n) ∈ Q := tsum_mem (s := Q) closed hf
    obtain ⟨C, hC⟩ := (bounded _ hy).exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have tail : (∑' n, f n) - f n ∈ Q := by
      have e := hs.sum_add_tsum_compl (s := {n})
      rw [Finset.sum_singleton] at e
      rw [← e, add_sub_cancel_left]
      exact tsum_mem (s := Q) closed (fun i : {i : ℕ // i ∉ ({n} : Finset ℕ)} ↦ hf i.val)
    have diff : (∑' i, f i) - r n • u n ∈ P := by
      convert P.add_mem (show (∑' i, f i) - f n ∈ P from tail) (P.smul_mem (hr n) (hv n)) using 1
      dsimp [f]; rw [smul_add]; abel
    have bound := hC (r n • u n) ⟨P.smul_mem (hr n) (hu n), diff⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr n), normu, mul_one] at bound
    dsimp [r] at bound; linarith

end MathlibExt.OrderSqueeze
