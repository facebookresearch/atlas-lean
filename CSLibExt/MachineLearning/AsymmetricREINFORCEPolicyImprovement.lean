/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AsymmetricREINFORCE
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Policy improvement by the limit policies of asymmetric REINFORCE

Let `Y` be a finite set of responses, `r : Y → ℝ` a reward, `μ` a behavior policy and `V < V^μ` a
baseline. The limit-policy operator `T_V` of asymmetric REINFORCE (`limitPolicy`) can be iterated,
each limit policy becoming the next behavior policy: this is the policy improvement scheme of
Arnal, Narozniak, Cabannes, Tang, Kempe and Munos, whose Theorem 4.3 is `policy_improvement`.

## Main definitions

* `iterateLimitPolicy μ r V hV n`: the iterate `(T_V)^n μ`, defined since every iterate has
  expected reward above `V`.

## Main statements

* `expectedReward_le_limitPolicy`: `V^{T_V μ} ≥ V^μ`, for every behavior policy.
* `exists_tendsto_iterateLimitPolicy`: the expected rewards of the iterates converge to the
  maximum `M` of `r` on the responses that `T_V μ` charges, and the mass off `{r = M}` decays
  geometrically.
* `threshold_mono`, `threshold_le_add`: the threshold `τ_{μ,V}` is nondecreasing and
  `1`-Lipschitz in `V`.
* `policy_improvement`: Theorem 4.3, for a behavior policy with full support.

## Implementation notes

The proof follows Appendix A.2 of the source. After one step every charged response has reward
above `V`, so the threshold vanishes and the operator multiplies each probability by `r(y) - V`.
For the first part, `π(y)(r(y) - V) ≥ (V^μ - V)(2π(y) - μ(y))` for `π = T_V μ` replaces the
source's Cauchy–Schwarz step. For the third part, the baselines whose limit is optimal are those
for which `T_V μ` charges a maximizer of `r`; they form a down-set, as the threshold is monotone
in `V`, and an open one, as it is continuous in `V`.

## References

* C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric REINFORCE for
  off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural
  Information Processing Systems 38 (NeurIPS 2025), Section 4 and Appendix A.2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.AsymmetricREINFORCE

open Convexity Finset Filter Topology

variable {Y : Type*} [Fintype Y]

private lemma univ_nonempty_of_stdSimplex (μ : StdSimplex ℝ Y) : (univ : Finset Y).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := StdSimplex.total_of_fintype μ
  simp [h] at this

-- On a set where a sum of positive parts is positive, it decreases strictly in the threshold.
private lemma sum_max_sub_lt_sum_max_sub {a : Y → ℝ} {t t' : ℝ} (h : t < t')
    (hpos : 0 < ∑ y, max (a y - t') 0) : ∑ y, max (a y - t') 0 < ∑ y, max (a y - t) 0 := by
  obtain ⟨y₀, -, hy₀⟩ : ∃ y ∈ (univ : Finset Y), 0 < max (a y - t') 0 := by
    by_contra hne
    simp only [mem_univ, true_and, not_exists, not_lt] at hne
    exact hpos.ne' (sum_eq_zero fun y _ => le_antisymm (hne y) (le_max_right _ _))
  have hy₀' : 0 < a y₀ - t' := by
    rcases le_or_gt (a y₀ - t') 0 with h' | h'
    · simp [max_eq_right h'] at hy₀
    · exact h'
  refine sum_lt_sum (fun y _ => max_le_max (by linarith) le_rfl) ⟨y₀, mem_univ _, ?_⟩
  rw [max_eq_left hy₀'.le]
  exact (by linarith : a y₀ - t' < a y₀ - t).trans_le (le_max_left _ _)

-- The threshold is nonnegative.
theorem threshold_nonneg (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) : 0 ≤ threshold μ r V hV := by
  by_contra! h
  have hs := sum_max_sub_threshold μ r hV
  rw [← sum_weight_mul_sub μ r V] at hs
  have : ∑ y, μ.weights y * (r y - V) < ∑ y, max (μ.weights y * (r y - V) - threshold μ r V hV) 0 :=
    sum_lt_sum_of_nonempty (univ_nonempty_of_stdSimplex μ) fun y _ =>
      (by linarith : μ.weights y * (r y - V) <
        μ.weights y * (r y - V) - threshold μ r V hV).trans_le (le_max_left _ _)
  linarith

-- When every `μ(y)(r(y) - V)` is nonnegative, the threshold is `0`.
theorem threshold_eq_zero (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (h : ∀ y, 0 ≤ μ.weights y * (r y - V)) :
    threshold μ r V hV = 0 := by
  refine (eq_threshold μ r hV ?_).symm
  rw [← sum_weight_mul_sub μ r V]
  exact sum_congr rfl fun y _ => by rw [sub_zero, max_eq_left (h y)]

-- A response charged by `T_V μ` has `μ(y)(r(y) - V) > τ_{μ,V}`.
theorem lt_of_limitPolicy_weights_ne_zero (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) {y : Y} (hy : (limitPolicy μ r V hV).weights y ≠ 0) :
    threshold μ r V hV < μ.weights y * (r y - V) := by
  rw [limitPolicy_weights] at hy
  by_contra! h
  exact hy (by rw [max_eq_right (by linarith)]; simp)

-- A response charged by `T_V μ` has reward above `V` and positive behavior probability.
theorem weights_pos_and_lt_of_limitPolicy_weights_ne_zero (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) {y : Y} (hy : (limitPolicy μ r V hV).weights y ≠ 0) :
    0 < μ.weights y ∧ V < r y := by
  have h := (threshold_nonneg μ r hV).trans_lt (lt_of_limitPolicy_weights_ne_zero μ r hV hy)
  have hμ : 0 < μ.weights y := lt_of_le_of_ne (μ.nonneg y) (by rintro h0; simp [← h0] at h)
  exact ⟨hμ, by nlinarith⟩

-- Part 1: `V^{T_V μ} ≥ V^μ`.
theorem expectedReward_le_limitPolicy (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) :
    expectedReward r μ ≤ expectedReward r (limitPolicy μ r V hV) := by
  set π := limitPolicy μ r V hV
  set b := expectedReward r μ - V with hb_def
  have hb : 0 < b := sub_pos.2 hV
  have hτ := threshold_nonneg μ r hV
  have key : ∀ y, b * (2 * π.weights y - μ.weights y) ≤ π.weights y * (r y - V) := by
    intro y
    by_cases hy : π.weights y = 0
    · rw [hy]; nlinarith [μ.nonneg y, mul_nonneg hb.le (μ.nonneg y)]
    · obtain ⟨hμ, -⟩ := weights_pos_and_lt_of_limitPolicy_weights_ne_zero μ r hV hy
      have hlt := lt_of_limitPolicy_weights_ne_zero μ r hV hy
      have hw : b * π.weights y = μ.weights y * (r y - V) - threshold μ r V hV := by
        simp only [π, limitPolicy_weights, max_eq_left (sub_nonneg.2 hlt.le), ← hb_def]
        field_simp
      have hπ0 : 0 ≤ π.weights y := π.nonneg y
      refine le_of_mul_le_mul_left ?_ hμ
      nlinarith [sq_nonneg (π.weights y - μ.weights y), mul_nonneg hτ hπ0]
  have hsum := sum_le_sum fun y (_ : y ∈ univ) => key y
  rw [sum_weight_mul_sub π r V, ← mul_sum, sum_sub_distrib, ← mul_sum,
    StdSimplex.total_of_fintype, StdSimplex.total_of_fintype] at hsum
  linarith

-- `V < V^{T_V μ}` when `V < V^μ`.
theorem lt_expectedReward_limitPolicy (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) : V < expectedReward r (limitPolicy μ r V hV) :=
  hV.trans_le (expectedReward_le_limitPolicy μ r hV)

-- One step of the policy improvement scheme, on the policies with expected reward above `V`.
@[nolint docBlame]
noncomputable def limitPolicyStep (r : Y → ℝ) (V : ℝ)
    (p : {π : StdSimplex ℝ Y // V < expectedReward r π}) :
    {π : StdSimplex ℝ Y // V < expectedReward r π} :=
  ⟨limitPolicy p.1 r V p.2, lt_expectedReward_limitPolicy p.1 r p.2⟩

-- The iterates `(T_V)^n μ`, defined since `V^{(T_V)^n μ} ≥ V^μ > V`.
@[nolint docBlame]
noncomputable def iterateLimitPolicy (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (hV : V < expectedReward r μ) (n : ℕ) : StdSimplex ℝ Y :=
  ((limitPolicyStep r V)^[n] ⟨μ, hV⟩).1

-- Each iterate has expected reward above `V`.
theorem lt_expectedReward_iterateLimitPolicy (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (n : ℕ) :
    V < expectedReward r (iterateLimitPolicy μ r V hV n) :=
  ((limitPolicyStep r V)^[n] ⟨μ, hV⟩).2

@[simp] theorem iterateLimitPolicy_zero (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) : iterateLimitPolicy μ r V hV 0 = μ :=
  rfl

theorem iterateLimitPolicy_succ (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (n : ℕ) :
    iterateLimitPolicy μ r V hV (n + 1) =
      limitPolicy (iterateLimitPolicy μ r V hV n) r V
        (lt_expectedReward_iterateLimitPolicy μ r hV n) := by
  simp only [iterateLimitPolicy, Function.iterate_succ_apply']
  rfl

theorem iterateLimitPolicy_one (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) : iterateLimitPolicy μ r V hV 1 = limitPolicy μ r V hV :=
  iterateLimitPolicy_succ μ r hV 0

-- Every `T_V μ(y)(r(y) - V)` is nonnegative.
theorem limitPolicy_weights_mul_sub_nonneg (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (y : Y) :
    0 ≤ (limitPolicy μ r V hV).weights y * (r y - V) := by
  by_cases hy : (limitPolicy μ r V hV).weights y = 0
  · simp [hy]
  · exact mul_nonneg ((limitPolicy μ r V hV).nonneg y)
      (sub_nonneg.2 (weights_pos_and_lt_of_limitPolicy_weights_ne_zero μ r hV hy).2.le)

-- When every `π(y)(r(y) - V)` is nonnegative, `T_V π(y) = π(y)(r(y) - V) / (V^π - V)`.
theorem limitPolicy_weights_of_nonneg (π : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r π) (h : ∀ y, 0 ≤ π.weights y * (r y - V)) (y : Y) :
    (limitPolicy π r V hV).weights y = π.weights y * (r y - V) / (expectedReward r π - V) := by
  rw [limitPolicy_weights, threshold_eq_zero π r hV h, sub_zero, max_eq_left (h y)]

-- From the second iterate on, the operator multiplies each probability by `r(y) - V`:
-- `(T_V)^{n+2} μ(y) = (T_V)^{n+1} μ(y)(r(y) - V) / (V^{(T_V)^{n+1} μ} - V)`.
theorem iterateLimitPolicy_succ_succ_weights (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (n : ℕ) (y : Y) :
    (iterateLimitPolicy μ r V hV (n + 2)).weights y =
      (iterateLimitPolicy μ r V hV (n + 1)).weights y * (r y - V) /
        (expectedReward r (iterateLimitPolicy μ r V hV (n + 1)) - V) := by
  rw [iterateLimitPolicy_succ μ r hV (n + 1)]
  refine limitPolicy_weights_of_nonneg _ r _ (fun z => ?_) y
  rw [iterateLimitPolicy_succ μ r hV n]
  exact limitPolicy_weights_mul_sub_nonneg _ r _ z

-- The iterates from the first on charge only responses charged by `T_V μ`.
theorem limitPolicy_weights_ne_zero_of_iterate (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (n : ℕ) {y : Y}
    (hy : (iterateLimitPolicy μ r V hV (n + 1)).weights y ≠ 0) :
    (limitPolicy μ r V hV).weights y ≠ 0 := by
  induction n with
  | zero => rwa [iterateLimitPolicy_one] at hy
  | succ n ih =>
    apply ih
    rw [iterateLimitPolicy_succ_succ_weights] at hy
    intro h
    exact hy (by rw [h, zero_mul, zero_div])

-- Part 2, with the limit: the maximum `M` of `r` on the responses charged by `T_V μ`.
theorem exists_tendsto_iterateLimitPolicy (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) :
    ∃ M : ℝ, (∃ y, (limitPolicy μ r V hV).weights y ≠ 0 ∧ r y = M) ∧
      (∀ y, (limitPolicy μ r V hV).weights y ≠ 0 → r y ≤ M) ∧
      Tendsto (fun n => expectedReward r (iterateLimitPolicy μ r V hV n)) atTop (𝓝 M) ∧
      ∃ c < 1, ∀ n : ℕ,
        ∑ y ∈ univ.filter (fun y => r y ≠ M), (iterateLimitPolicy μ r V hV n).weights y ≤
          c ^ n := by
  set π₁ := limitPolicy μ r V hV with hπ₁
  set S₁ := univ.filter (fun y => π₁.weights y ≠ 0)
  have hS₁ : S₁.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have := StdSimplex.total_of_fintype π₁
    simp only [mem_univ, ne_eq, not_not, true_implies] at h
    simp [h] at this
  obtain ⟨yM, hyM, hmax⟩ := exists_max_image S₁ r hS₁
  set M := r yM
  have hyM' : π₁.weights yM ≠ 0 := (mem_filter.1 hyM).2
  have hle : ∀ y, π₁.weights y ≠ 0 → r y ≤ M := fun y hy => hmax y (by simp [S₁, hy])
  have hgtV : ∀ y, π₁.weights y ≠ 0 → V < r y := fun y hy =>
    (weights_pos_and_lt_of_limitPolicy_weights_ne_zero μ r hV hy).2
  have hw : 0 < M - V := sub_pos.2 (hgtV yM hyM')
  -- The ratio `q < 1` of the gaps of the suboptimal charged responses to the best one.
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ y, π₁.weights y ≠ 0 → r y ≠ M → r y - V ≤ q * (M - V) := by
    set T := S₁.filter (fun y => r y < M)
    by_cases hT : T.Nonempty
    · obtain ⟨yq, hyq, hqmax⟩ := exists_max_image T r hT
      have hyq' := mem_filter.1 hyq
      refine ⟨(r yq - V) / (M - V), div_nonneg (sub_nonneg.2 (hgtV yq
        (mem_filter.1 hyq'.1).2).le) hw.le, (div_lt_one hw).2 (by linarith [hyq'.2]),
        fun y hy hne => ?_⟩
      rw [div_mul_cancel₀ _ hw.ne']
      have : r y ≤ r yq := hqmax y (mem_filter.2 ⟨by simp [S₁, hy],
        lt_of_le_of_ne (hle y hy) hne⟩)
      linarith
    · refine ⟨0, le_rfl, one_pos, fun y hy hne => absurd ⟨y, ?_⟩ hT⟩
      exact mem_filter.2 ⟨by simp [S₁, hy], lt_of_le_of_ne (hle y hy) hne⟩
  set ρ : ℕ → StdSimplex ℝ Y := fun n => iterateLimitPolicy μ r V hV (n + 1) with hρ
  have hsupp : ∀ n y, (ρ n).weights y ≠ 0 → π₁.weights y ≠ 0 := fun n y hy =>
    limitPolicy_weights_ne_zero_of_iterate μ r hV n hy
  set O := univ.filter (fun y => r y ≠ M)
  set I := univ.filter (fun y => r y = M)
  set u : ℕ → ℝ := fun n => ∑ y ∈ O, (ρ n).weights y with hu
  set m := ∑ y ∈ I, π₁.weights y with hm_def
  have hsum : ∀ f : Y → ℝ, ∑ y, f y = ∑ y ∈ O, f y + ∑ y ∈ I, f y := by
    intro f
    rw [← sum_filter_add_sum_filter_not univ (fun y => r y ≠ M) f]
    congr 1
    simp only [I, ne_eq, not_not]
  have hsplit : ∀ π : StdSimplex ℝ Y, ∑ y ∈ O, π.weights y = 1 - ∑ y ∈ I, π.weights y := by
    intro π
    have := hsum π.weights
    rw [StdSimplex.total_of_fintype] at this
    linarith
  have hm : 0 < m := (lt_of_le_of_ne (π₁.nonneg yM) (Ne.symm hyM')).trans_le
    (single_le_sum (fun y _ => π₁.nonneg y) (by simp [I, M]))
  have hm1 : m ≤ 1 := by
    have := hsplit π₁
    have : 0 ≤ ∑ y ∈ O, π₁.weights y := sum_nonneg fun y _ => π₁.nonneg y
    linarith
  have hu0 : u 0 = 1 - m := by
    simp only [hu, hρ, zero_add, iterateLimitPolicy_one]
    exact hsplit π₁
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n => sum_nonneg fun y _ => (ρ n).nonneg y
  -- One step of the iteration contracts the mass off the maximizers.
  set ρr := q / (q + m * (1 - q)) with hρr
  have hden : 0 < q + m * (1 - q) := by nlinarith
  have hρr0 : 0 ≤ ρr := div_nonneg hq0 hden.le
  have hρr1 : ρr < 1 := (div_lt_one hden).2 (by nlinarith)
  have hstep : ∀ n, u n ≤ 1 - m → u (n + 1) ≤ ρr * u n := by
    intro n hun
    set D := expectedReward r (ρ n) - V
    have hD : 0 < D := sub_pos.2 (lt_expectedReward_iterateLimitPolicy μ r hV (n + 1))
    set X := ∑ y ∈ O, (ρ n).weights y * (r y - V)
    have hDsum : D = X + (M - V) * (1 - u n) := by
      have h1 : D = ∑ y, (ρ n).weights y * (r y - V) := (sum_weight_mul_sub _ r V).symm
      have h2 : ∑ y ∈ I, (ρ n).weights y * (r y - V) = (M - V) * ∑ y ∈ I, (ρ n).weights y := by
        rw [mul_sum]
        exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]; ring
      have h3 : u n = 1 - ∑ y ∈ I, (ρ n).weights y := hsplit (ρ n)
      rw [h1, hsum, h2, h3]
      ring
    have hX0 : 0 ≤ X := sum_nonneg fun y _ => by
      rw [hρ]; dsimp only
      rw [iterateLimitPolicy_succ]
      exact limitPolicy_weights_mul_sub_nonneg _ r _ y
    have hXle : X ≤ q * (M - V) * u n := by
      rw [hu, mul_sum]
      refine sum_le_sum fun y hy => ?_
      by_cases h0 : (ρ n).weights y = 0
      · rw [h0]; simp
      · have := mul_le_mul_of_nonneg_left (hq y (hsupp n y h0) (mem_filter.1 hy).2)
          ((ρ n).nonneg y)
        linarith
    have hun1 : u (n + 1) = X / D := by
      change ∑ y ∈ O, (iterateLimitPolicy μ r V hV (n + 1 + 1)).weights y =
        (∑ y ∈ O, (ρ n).weights y * (r y - V)) / D
      rw [sum_div]
      exact sum_congr rfl fun y _ => iterateLimitPolicy_succ_succ_weights μ r hV n y
    rw [hun1, hρr, div_le_iff₀ hD, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden,
      hDsum]
    have hF : 0 ≤ q + m * (1 - q) - q * u n := by nlinarith
    have hA : X * (q + m * (1 - q) - q * u n) ≤ q * (M - V) * u n * (q + m * (1 - q) - q * u n) :=
      mul_le_mul_of_nonneg_right hXle hF
    have hB : q * (M - V) * u n * ((1 - q) * (m - 1 + u n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hq0 hw.le) (hu_nonneg n))
        (mul_nonpos_of_nonneg_of_nonpos
        (by linarith) (by linarith))
    nlinarith
  have hbound : ∀ n, u n ≤ (1 - m) * ρr ^ n := by
    intro n
    induction n with
    | zero => simp [hu0]
    | succ n ih =>
      have hpow : ρr ^ n ≤ 1 := pow_le_one₀ hρr0 hρr1.le
      have hun : u n ≤ 1 - m := ih.trans (by nlinarith)
      calc u (n + 1) ≤ ρr * u n := hstep n hun
        _ ≤ ρr * ((1 - m) * ρr ^ n) := mul_le_mul_of_nonneg_left ih hρr0
        _ = (1 - m) * ρr ^ (n + 1) := by ring
  have hlim0 : Tendsto (fun n => (M - V) * ((1 - m) * ρr ^ n)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρr0 hρr1).const_mul (1 - m)).const_mul
      (M - V)
  have hgap : ∀ n, 0 ≤ M - expectedReward r (ρ n) ∧
      M - expectedReward r (ρ n) ≤ (M - V) * ((1 - m) * ρr ^ n) := by
    intro n
    have hrepr : M - expectedReward r (ρ n) = ∑ y ∈ O, (ρ n).weights y * (M - r y) := by
      have h1 : M - expectedReward r (ρ n) = ∑ y, (ρ n).weights y * (M - r y) := by
        simp only [expectedReward, mul_sub, sum_sub_distrib, ← sum_mul,
          StdSimplex.total_of_fintype, one_mul]
      have : ∑ y ∈ I, (ρ n).weights y * (M - r y) = 0 :=
        sum_eq_zero fun y hy => by rw [(mem_filter.1 hy).2, sub_self, mul_zero]
      rw [h1, hsum, this, add_zero]
    rw [hrepr]
    have hterm : ∀ y ∈ O, 0 ≤ (ρ n).weights y * (M - r y) ∧
        (ρ n).weights y * (M - r y) ≤ (M - V) * (ρ n).weights y := by
      intro y _
      by_cases h0 : (ρ n).weights y = 0
      · simp [h0]
      · have h1 := hle y (hsupp n y h0)
        have h2 := hgtV y (hsupp n y h0)
        have h3 := (ρ n).nonneg y
        have h4 := mul_le_mul_of_nonneg_left (by linarith : M - r y ≤ M - V) h3
        exact ⟨mul_nonneg h3 (by linarith), by linarith⟩
    refine ⟨sum_nonneg fun y hy => (hterm y hy).1, ?_⟩
    calc ∑ y ∈ O, (ρ n).weights y * (M - r y) ≤ ∑ y ∈ O, (M - V) * (ρ n).weights y :=
          sum_le_sum fun y hy => (hterm y hy).2
      _ = (M - V) * u n := by rw [← mul_sum]
      _ ≤ (M - V) * ((1 - m) * ρr ^ n) := mul_le_mul_of_nonneg_left (hbound n) hw.le
  have htend : Tendsto (fun n => expectedReward r (ρ n)) atTop (𝓝 M) := by
    have hlo : Tendsto (fun n => M - (M - V) * ((1 - m) * ρr ^ n)) atTop (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).sub hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · linarith [(hgap n).2]
    · linarith [(hgap n).1]
  refine ⟨M, ⟨yM, hyM', rfl⟩, hle, (tendsto_add_atTop_iff_nat 1).1 htend, max (1 - m) ρr,
    max_lt (by linarith) hρr1, fun n => ?_⟩
  cases n with
  | zero =>
    simp only [iterateLimitPolicy_zero, pow_zero]
    calc ∑ y ∈ O, μ.weights y ≤ ∑ y, μ.weights y :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => μ.nonneg y
      _ = 1 := StdSimplex.total_of_fintype μ
  | succ n =>
    calc ∑ y ∈ O, (iterateLimitPolicy μ r V hV (n + 1)).weights y = u n := rfl
      _ ≤ (1 - m) * ρr ^ n := hbound n
      _ ≤ max (1 - m) ρr * max (1 - m) ρr ^ n :=
          mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hρr0 (le_max_right _ _) n)
            (pow_nonneg hρr0 n) ((by linarith : (0 : ℝ) ≤ 1 - m).trans (le_max_left _ _))
      _ = max (1 - m) ρr ^ (n + 1) := by ring

-- `τ_{μ,V}` is monotone in `V`.
theorem threshold_mono (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V₁ V₂ : ℝ} (h12 : V₁ ≤ V₂)
    (h₁ : V₁ < expectedReward r μ) (h₂ : V₂ < expectedReward r μ) :
    threshold μ r V₁ h₁ ≤ threshold μ r V₂ h₂ := by
  by_contra! h
  have hs₁ := sum_max_sub_threshold μ r h₁
  have hs₂ := sum_max_sub_threshold μ r h₂
  have hlt := sum_max_sub_lt_sum_max_sub (a := fun y => μ.weights y * (r y - V₁)) h
    (by rw [hs₁]; linarith)
  have hle : ∑ y, max (μ.weights y * (r y - V₁) - threshold μ r V₂ h₂) 0 ≤
      ∑ y, (max (μ.weights y * (r y - V₂) - threshold μ r V₂ h₂) 0 +
        μ.weights y * (V₂ - V₁)) := by
    refine sum_le_sum fun y _ => ?_
    have hd : 0 ≤ μ.weights y * (V₂ - V₁) := mul_nonneg (μ.nonneg y) (sub_nonneg.2 h12)
    rw [max_le_iff]
    constructor
    · have := le_max_left (μ.weights y * (r y - V₂) - threshold μ r V₂ h₂) 0
      nlinarith
    · linarith [le_max_right (μ.weights y * (r y - V₂) - threshold μ r V₂ h₂) 0]
  rw [sum_add_distrib, ← sum_mul, StdSimplex.total_of_fintype, hs₂] at hle
  linarith

-- `τ_{μ,V₂} ≤ τ_{μ,V₁} + (V₂ - V₁)` for `V₁ ≤ V₂`.
theorem threshold_le_add (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V₁ V₂ : ℝ} (h12 : V₁ ≤ V₂)
    (h₁ : V₁ < expectedReward r μ) (h₂ : V₂ < expectedReward r μ) :
    threshold μ r V₂ h₂ ≤ threshold μ r V₁ h₁ + (V₂ - V₁) := by
  by_contra! h
  set δ := V₂ - V₁
  have hs₁ := sum_max_sub_threshold μ r h₁
  have hs₂ := sum_max_sub_threshold μ r h₂
  have hlt := sum_max_sub_lt_sum_max_sub (a := fun y => μ.weights y * (r y - V₂)) h
    (by rw [hs₂]; linarith)
  set x : Y → ℝ := fun y => μ.weights y * (r y - V₁) - threshold μ r V₁ h₁
  have hmono : ∑ y, max (μ.weights y * (r y - V₂) - (threshold μ r V₁ h₁ + δ)) 0 ≤
      ∑ y, max (x y - δ) 0 := by
    refine sum_le_sum fun y _ => max_le_max ?_ le_rfl
    have : μ.weights y * (r y - V₂) ≤ μ.weights y * (r y - V₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (μ.nonneg y)
    simp only [x]
    linarith
  have hcap : ∑ y, max (x y - δ) 0 ≤ expectedReward r μ - V₂ := by
    by_cases hact : ∃ y₀, δ < x y₀
    · classical
      obtain ⟨y₀, hy₀⟩ := hact
      have hterm : ∀ y, max (x y - δ) 0 ≤ max (x y) 0 := fun y =>
        max_le_max (by linarith [sub_nonneg.2 h12]) le_rfl
      have hs₁' : ∑ y, max (x y) 0 = expectedReward r μ - V₁ := hs₁
      have hδ : δ = V₂ - V₁ := rfl
      have hδ0 : 0 ≤ δ := sub_nonneg.2 h12
      rw [← add_sum_erase _ _ (mem_univ y₀)]
      rw [← add_sum_erase _ _ (mem_univ y₀)] at hs₁'
      have h1 : max (x y₀ - δ) 0 = max (x y₀) 0 - δ := by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have h2 := sum_le_sum fun y (_ : y ∈ univ.erase y₀) => hterm y
      rw [h1]
      linarith
    · push Not at hact
      rw [sum_eq_zero fun y _ => max_eq_right (by linarith [hact y])]
      linarith
  linarith

-- For `V < V^μ`, a limit of the expected rewards of the iterates is optimal exactly when `T_V μ`
-- charges a maximizer of `r`.
theorem eq_ciSup_iff_of_tendsto (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) {L : ℝ}
    (hL : Tendsto (fun n => expectedReward r (iterateLimitPolicy μ r V hV n)) atTop (𝓝 L)) :
    L = ⨆ y, r y ↔ ∃ y, r y = ⨆ z, r z ∧ threshold μ r V hV < μ.weights y * (r y - V) := by
  obtain ⟨M, ⟨yM, hyM, rfl⟩, hle, hM, -⟩ := exists_tendsto_iterateLimitPolicy μ r hV
  rw [tendsto_nhds_unique hL hM]
  constructor
  · intro h
    exact ⟨yM, h, lt_of_limitPolicy_weights_ne_zero μ r hV hyM⟩
  · rintro ⟨y, hy, hlt⟩
    have hne : (limitPolicy μ r V hV).weights y ≠ 0 := by
      rw [limitPolicy_weights]
      exact (div_pos (lt_max_of_lt_left (sub_pos.2 hlt)) (sub_pos.2 hV)).ne'
    exact le_antisymm (le_ciSup (Set.finite_range r).bddAbove yM) (hy ▸ hle y hne)

-- If `μ` charges no maximizer of `r`, the conclusion of the third part fails: no limit is optimal,
-- so no threshold `V₀` exists.
theorem not_exists_threshold_of_weights_eq_zero (μ : StdSimplex ℝ Y) (r : Y → ℝ)
    (h : ∀ y, r y = ⨆ z, r z → μ.weights y = 0) :
    ¬ ∃ V₀ : ℝ, ∀ (V' : ℝ) (hV' : V' < expectedReward r μ) (Vinf : ℝ),
      Tendsto (fun n => expectedReward r (iterateLimitPolicy μ r V' hV' n)) atTop (𝓝 Vinf) →
        (Vinf = ⨆ y, r y ↔ V' < V₀) := by
  rintro ⟨V₀, hV₀⟩
  set V' := min V₀ (expectedReward r μ) - 1
  have hV' : V' < expectedReward r μ := by linarith [min_le_right V₀ (expectedReward r μ)]
  obtain ⟨L, -, -, hL, -⟩ := exists_tendsto_iterateLimitPolicy μ r hV'
  obtain ⟨y, hy, hlt⟩ := (eq_ciSup_iff_of_tendsto μ r hV' hL).1
    ((hV₀ V' hV' L hL).2 (by linarith [min_le_left V₀ (expectedReward r μ)]))
  rw [h y hy, zero_mul] at hlt
  exact (threshold_nonneg μ r hV').not_gt hlt

/-- **Policy improvement by the limit policies of asymmetric REINFORCE.** Let $Y$ be a finite
set, let $r : Y \to \mathbb{R}$ be a reward, let $\mu$ be a policy with support $Y$, a probability
distribution on $Y$ with $\mu(y) > 0$ for every $y$, let $V^\pi = \mathbb{E}_{y \sim \pi}[r(y)]$ be
the expected reward of a policy $\pi$, let $V < V^\mu$, and let $\mathcal{T}_V$ be the limit-policy
operator of asymmetric REINFORCE. Then:

1. $V^{\mathcal{T}_V \mu} \ge V^\mu$.
2. The sequence of expected rewards $V^{(\mathcal{T}_V)^n \mu}$ converges to some limit expected
   reward $V^\infty$. Let $Y^\infty = \{y \in Y : r(y) = V^\infty\}$. Then there is $c < 1$ such
   that $\sum_{y \notin Y^\infty} \bigl((\mathcal{T}_V)^n \mu\bigr)(y) \le c^n$ for every $n$.
3. There exists $V_{0,\mu}$ such that, for every baseline $V < V^\mu$, the limit expected reward
   $V^\infty$ is optimal, that is $V^\infty = \max_{y \in Y} r(y)$, if and only if
   $V < V_{0,\mu}$.

In Lean the policies are `StdSimplex ℝ Y`, the expected reward is `expectedReward r π`, the
operator is `limitPolicy`, and the iterates are `iterateLimitPolicy μ r V hV n`; they are defined
because each has expected reward above `V` (`lt_expectedReward_iterateLimitPolicy`). The maximum
of `r` is `⨆ y, r y`. In the third part the baseline is `V'`, and the limit expected reward is
any limit of the expected rewards of the iterates for `V'`; it exists by the second part. The
first two parts hold without full support (`expectedReward_le_limitPolicy`,
`exists_tendsto_iterateLimitPolicy`); the third holds only if `μ` charges a maximizer of `r`
(`not_exists_threshold_of_weights_eq_zero`).

Source: C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric
REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*,
NeurIPS 2025, Theorem 4.3 (Section 4, pp. 5–6; proof in Appendix A.2, pp. 22–23): "Theorem 4.3.
[Policy improvement dynamics] Let $\mu$ be any policy with support $Y$, and let $V < V^\mu$.
1. Each application of the AsymRE algorithm increases the expected reward:
$V^{\mathcal{T}_V \mu} \ge V^\mu$. 2. The sequence of expected rewards
$V^{(\mathcal{T}_V)^n \mu}$ converges to some limit expected reward $V^\infty$. Let
$Y^\infty \overset{\mathrm{def}}{=} \{y : r(y) = V^\infty\}$. Then the mass of
$(\mathcal{T}_V)^n \mu$ concentrates exponentially fast on $Y^\infty$, i.e.
$\sum_{y \notin Y^\infty} ((\mathcal{T}_V)^n \mu)(y) \le c^n$ for some $c < 1$. 3. There exists
$V_{0,\mu}$ such that the corresponding limit reward is optimal (i.e.
$V^\infty = \max_{y \in Y} r(y)$) if and only if $V < V_{0,\mu}$." -/
theorem policy_improvement (μ : StdSimplex ℝ Y) (r : Y → ℝ) (hμ : ∀ y, 0 < μ.weights y) {V : ℝ}
    (hV : V < expectedReward r μ) :
    expectedReward r μ ≤ expectedReward r (limitPolicy μ r V hV) ∧
    (∃ Vinf : ℝ,
      Tendsto (fun n => expectedReward r (iterateLimitPolicy μ r V hV n)) atTop (𝓝 Vinf) ∧
      ∃ c < 1, ∀ n : ℕ,
        ∑ y ∈ univ.filter (fun y => r y ≠ Vinf), (iterateLimitPolicy μ r V hV n).weights y ≤
          c ^ n) ∧
    ∃ V₀ : ℝ, ∀ (V' : ℝ) (hV' : V' < expectedReward r μ) (Vinf : ℝ),
      Tendsto (fun n => expectedReward r (iterateLimitPolicy μ r V' hV' n)) atTop (𝓝 Vinf) →
        (Vinf = ⨆ y, r y ↔ V' < V₀) := by
  refine ⟨expectedReward_le_limitPolicy μ r hV, ?_, ?_⟩
  · obtain ⟨M, -, -, hM, c, hc, hmass⟩ := exists_tendsto_iterateLimitPolicy μ r hV
    exact ⟨M, hM, c, hc, hmass⟩
  -- Part 3: the baselines whose limit is optimal form `(-∞, V₀)`.
  set good : ∀ V' : ℝ, V' < expectedReward r μ → Prop := fun V' hV' =>
    ∃ y, r y = ⨆ z, r z ∧ threshold μ r V' hV' < μ.weights y * (r y - V')
  set G : Set ℝ := {V' | ∃ hV' : V' < expectedReward r μ, good V' hV'}
  have hY : Nonempty Y := (univ_nonempty_of_stdSimplex μ).to_subtype.map Subtype.val
  obtain ⟨ystar, hystar⟩ := exists_eq_ciSup_of_finite (f := r)
  have hGne : G.Nonempty := by
    set K := ∑ y, |r y|
    have hK : ∀ y, -K ≤ r y := fun y => by
      have := single_le_sum (f := fun y => |r y|) (fun y _ => abs_nonneg _) (mem_univ y)
      linarith [neg_abs_le (r y)]
    have hlow : -K - 1 < expectedReward r μ := by
      have : -K ≤ expectedReward r μ := by
        have h := sum_le_sum fun y (_ : y ∈ univ) =>
          mul_le_mul_of_nonneg_left (hK y) (μ.nonneg y)
        rw [← sum_mul, StdSimplex.total_of_fintype, one_mul] at h
        exact h
      linarith
    refine ⟨-K - 1, hlow, ystar, hystar, ?_⟩
    rw [threshold_eq_zero μ r hlow fun y => mul_nonneg (μ.nonneg y) (by linarith [hK y])]
    exact mul_pos (hμ ystar) (by linarith [hK ystar])
  have hGbdd : BddAbove G := ⟨expectedReward r μ, fun V' ⟨hV', _⟩ => hV'.le⟩
  refine ⟨sSup G, fun V' hV' Vinf hT => (eq_ciSup_iff_of_tendsto μ r hV' hT).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hlt⟩
    set g := μ.weights y * (r y - V') - threshold μ r V' hV'
    have hg : 0 < g := sub_pos.2 hlt
    have hμy := hμ y
    set ε := min (g / (2 * (μ.weights y + 1))) ((expectedReward r μ - V') / 2)
    have hε : 0 < ε := lt_min (div_pos hg (by positivity)) (by linarith)
    have hε₁ : ε ≤ g / (2 * (μ.weights y + 1)) := min_le_left _ _
    have hε₂ : ε ≤ (expectedReward r μ - V') / 2 := min_le_right _ _
    have hV'' : V' + ε < expectedReward r μ := by linarith
    have hτ := threshold_le_add μ r (by linarith : V' ≤ V' + ε) hV' hV''
    have hεg : (μ.weights y + 1) * ε ≤ g / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have := (le_div_iff₀ (by positivity : 0 < 2 * (μ.weights y + 1))).1 hε₁
      linarith
    refine lt_of_lt_of_le (by linarith : V' < V' + ε) (le_csSup hGbdd ⟨hV'', y, hy, ?_⟩)
    nlinarith
  · intro hlt
    obtain ⟨V'', ⟨hV'', y, hy, hlt''⟩, hV'V''⟩ := exists_lt_of_lt_csSup hGne hlt
    refine ⟨y, hy, ?_⟩
    have h1 := threshold_mono μ r hV'V''.le hV' hV''
    have h2 : μ.weights y * (r y - V'') ≤ μ.weights y * (r y - V') :=
      mul_le_mul_of_nonneg_left (by linarith) (μ.nonneg y)
    linarith

end Cslib.MachineLearning.AsymmetricREINFORCE
