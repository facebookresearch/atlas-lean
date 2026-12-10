/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AffineCongestionGame
public import MathlibExt.GameTheory.ExpectedCostPolynomials
public import MathlibExt.GameTheory.WeightedAtomicCongestionGame
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Price of anarchy `(3 + √5)/2` for weighted affine congestion games

Every weighted atomic congestion game with nonnegative weights and nonnegative affine latencies
is `(λ, μ)`-smooth with `λ = (5 + √5)/4` and `μ = (√5 - 1)/4`, so that `λ/(1 - μ) = φ² =
(3 + √5)/2`, where `φ` is the golden ratio. Hence pure Nash equilibria, and in expectation mixed
Nash equilibria and coarse correlated equilibria, cost at most `(3 + √5)/2` times any profile.
The weighted variant of the four-player example of Awerbuch, Azar and Epstein attains the bound.

## Main results

* `weighted_affine_priceOfAnarchy`: the smoothness, the bounds for pure and mixed Nash equilibria
  and for coarse correlated equilibria, the tight instance, and the bound `5/2` for unit weights
  with its tight instance.

## Implementation notes

* **Smoothness.** For a player `i` switching to `tᵢ`, the load of a resource of `tᵢ` is at most
  its load at `s` plus `wᵢ`. Summing over the players using it at `t`, a resource with latency
  `a x + b` contributes at most `a (z y + ∑ wᵢ²) + b z ≤ a (z y + z²) + b z`, where `y` and `z` are
  its loads at `s` and `t`. The inequality `z (y + z) ≤ λ z² + μ y²` holds since
  `λ z² - z y + μ y² - z² = (2c z - y)²/(4c)` with `c = λ - 1 = (1 + √5)/4` and `4 c μ = 1`.
* **Mixed equilibria.** The product of the mixed strategies is a coarse correlated
  equilibrium: the expected cost of switching to `a`, with the others mixing, is the
  pure-deviation cost polynomial at the weights (`ExpectedCostPolynomials`).
* **The tight instances** (`aaeGame`, with the weights `aaeWeight p` = `p, p, 1, 1`): the
  vertices `U`, `V`, `W`, the arcs `UV`, `UW`, `VW`, `WV` with latency `x` and `VU`, `WU` with
  latency `0`, and four players routing from `U` to `V`, from `U` to `W`, from `V` to `W` and from
  `W` to `V`, each by its arc or its two-arc path. All one-arc routes cost `2p² + 2`, the least
  over the `16` profiles for `p = φ` and for `p = 1`, and all two-arc routes form a pure Nash
  equilibrium of cost `4p² + 4p + 2`, which is `φ² (2φ² + 2)` for `p = φ` and `10 = (5/2) · 4` for
  `p = 1`.
* **Unit weights.** With unit weights the game is `main`'s unweighted congestion game with delays
  `a n + b`, whose pure Nash equilibria cost at most `5/2` times any profile
  (`AffineCongestionGame`).

The other declarations are helpers, each with a `--` comment.

## References

* Tim Roughgarden, *Routing Games*, in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani
  (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 18, Example 18.6,
  Theorem 18.23 and Exercise 18.2(a).
* Baruch Awerbuch, Yossi Azar and Amir Epstein, *The Price of Routing Unsplittable Flow*,
  SIAM Journal on Computing 42(1) (2013), 160–177 (STOC 2005); numbering of the authors' full
  version (the version read), Theorems 3.1 and 3.4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.WeightedAffinePoA

open Finset Convexity MvPolynomial
open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.MixedNashExistence
open scoped NNReal

/-! ### The smoothness parameters -/

-- The smoothness parameter `λ = (5 + √5)/4`.
noncomputable def smoothLambda : ℝ := (5 + √5) / 4

-- The smoothness parameter `μ = (√5 - 1)/4`.
noncomputable def smoothMu : ℝ := (√5 - 1) / 4

private theorem sqrt5_sq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

private theorem sqrt5_gt_two : (2 : ℝ) < √5 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem sqrt5_lt_three : √5 < (3 : ℝ) := by
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

-- `μ < 1`.
theorem smoothMu_lt_one : smoothMu < 1 := by
  unfold smoothMu
  linarith [sqrt5_lt_three]

-- `0 ≤ μ`.
theorem smoothMu_nonneg : 0 ≤ smoothMu := by
  unfold smoothMu
  linarith [sqrt5_gt_two]

-- `1 ≤ λ`.
theorem one_le_smoothLambda : 1 ≤ smoothLambda := by
  unfold smoothLambda
  linarith [sqrt5_gt_two]

-- `λ / (1 - μ) = (3 + √5)/2`.
theorem smoothLambda_div : smoothLambda / (1 - smoothMu) = (3 + √5) / 2 := by
  have h : (1 : ℝ) - smoothMu ≠ 0 := by linarith [smoothMu_lt_one]
  rw [div_eq_iff h]
  unfold smoothLambda smoothMu
  nlinarith [sqrt5_sq]

-- The inequality `z (y + z) ≤ λ z² + μ y²`, for all reals.
theorem mul_add_le_smooth (y z : ℝ) : z * (y + z) ≤ smoothLambda * z ^ 2 + smoothMu * y ^ 2 := by
  unfold smoothLambda smoothMu
  have h5 := sqrt5_sq
  have hc : 0 < (1 + √5) / 4 := by linarith [sqrt5_gt_two]
  -- `4 c (λ z² + μ y² - z (y + z)) = (2 c z - y)²` with `c = (1 + √5)/4`
  have key : 4 * ((1 + √5) / 4) * ((5 + √5) / 4 * z ^ 2 + (√5 - 1) / 4 * y ^ 2 - z * (y + z)) =
      (2 * ((1 + √5) / 4) * z - y) ^ 2 := by
    ring_nf
    rw [h5]
    ring
  have : 0 ≤ (5 + √5) / 4 * z ^ 2 + (√5 - 1) / 4 * y ^ 2 - z * (y + z) := by
    have hsq := sq_nonneg (2 * ((1 + √5) / 4) * z - y)
    rw [← key] at hsq
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 hsq
  linarith

/-! ### Smoothness and the bounds -/

section Smooth

variable {ι R : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)] [Fintype R] [DecidableEq R]
  (G : CongestionGame ι R S) (w : ι → ℝ≥0) {a b : R → ℝ} {latency : R → ℝ≥0 → ℝ}

omit [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype R] in
private theorem coe_weightedLoad (s : ∀ i, S i) (e : R) :
    (G.weightedLoad w s e : ℝ) = ∑ i, if e ∈ G.uses i (s i) then (w i : ℝ) else 0 := by
  rw [CongestionGame.weightedLoad_eq_sum_ite, NNReal.coe_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

omit [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype R] in
-- After player `i` switches to `tᵢ`, a resource's load is at most its load at `s` plus `wᵢ`.
private theorem weightedLoad_update_le (s t : ∀ i, S i) (i : ι) (e : R) :
    (G.weightedLoad w (Function.update s i (t i)) e : ℝ) ≤ G.weightedLoad w s e + w i := by
  rw [coe_weightedLoad, coe_weightedLoad, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_univ i)]
  have hrest : ∑ j ∈ univ.erase i, (if e ∈ G.uses j (Function.update s i (t i) j) then
      (w j : ℝ) else 0) = ∑ j ∈ univ.erase i, (if e ∈ G.uses j (s j) then (w j : ℝ) else 0) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hrest]
  have h1 : (if e ∈ G.uses i (Function.update s i (t i) i) then (w i : ℝ) else 0) ≤ w i := by
    split_ifs <;> simp
  have h2 : 0 ≤ (if e ∈ G.uses i (s i) then (w i : ℝ) else 0) := by split_ifs <;> simp
  linarith

-- The sum of squares of nonnegative reals is at most the square of their sum.
private theorem sum_sq_le_sq_sum {α : Type*} (s : Finset α) (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
  rw [sq, sum_mul]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hx j) hi) (hx i)

omit [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] in
-- The weighted social cost with affine latencies, as a sum over resources.
private theorem weightedSocialCost_affine (hlat : ∀ e x, latency e x = a e * x + b e)
    (s : ∀ i, S i) :
    G.weightedSocialCost w latency s =
      ∑ e, (a e * (G.weightedLoad w s e : ℝ) ^ 2 + b e * G.weightedLoad w s e) := by
  rw [CongestionGame.weightedSocialCost_eq_sum_resources]
  exact sum_congr rfl fun e _ => by rw [hlat]; ring

omit [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype R] in
-- The social cost of the player costs is the weighted social cost.
private theorem socialCost_eq (s : ∀ i, S i) :
    socialCost (G.weightedCost w latency) s = G.weightedSocialCost w latency s :=
  (CongestionGame.weightedSocialCost_eq_sum_weightedCost G w latency s).symm

omit [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] in
-- Weighted congestion games with nonnegative affine latencies are `(λ, μ)`-smooth.
theorem isSmooth_of_affine (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e x, latency e x = a e * x + b e) :
    IsSmooth (G.weightedCost w latency) smoothLambda smoothMu := by
  intro s t
  set L : (∀ i, S i) → R → ℝ := fun s e => (G.weightedLoad w s e : ℝ) with hL
  -- each player's deviation cost, with the load bounded by the load at `s` plus its weight
  have hdev : ∀ i, G.weightedCost w latency i (Function.update s i (t i)) ≤
      ∑ e, if e ∈ G.uses i (t i) then (w i : ℝ) * (a e * (L s e + w i) + b e) else 0 := by
    intro i
    rw [CongestionGame.weightedCost_eq_sum, Function.update_self, ← sum_filter,
      filter_mem_eq_inter, univ_inter]
    refine sum_le_sum fun e _ => ?_
    rw [hlat]
    have := weightedLoad_update_le G w s t i e
    have hw : (0 : ℝ) ≤ w i := (w i).2
    exact mul_le_mul_of_nonneg_left (by nlinarith [ha e]) hw
  -- swap the sums and bound each resource's contribution
  have hres : ∀ e, ∑ i, (if e ∈ G.uses i (t i) then (w i : ℝ) * (a e * (L s e + w i) + b e)
      else 0) ≤ smoothLambda * (a e * L t e ^ 2 + b e * L t e) + smoothMu * (a e * L s e ^ 2) := by
    intro e
    have hLt : L t e = ∑ i, if e ∈ G.uses i (t i) then (w i : ℝ) else 0 := coe_weightedLoad G w t e
    have hexp : ∑ i, (if e ∈ G.uses i (t i) then (w i : ℝ) * (a e * (L s e + w i) + b e)
        else 0) = a e * (L t e * L s e + ∑ i, (if e ∈ G.uses i (t i) then (w i : ℝ) else 0) ^ 2)
          + b e * L t e := by
      rw [hLt, mul_add, sum_mul, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hsq := sum_sq_le_sq_sum univ (fun i => if e ∈ G.uses i (t i) then (w i : ℝ) else 0)
      fun i => by split_ifs <;> simp
    rw [← hLt] at hsq
    have hsm := mul_add_le_smooth (L s e) (L t e)
    have hLt0 : 0 ≤ L t e := (G.weightedLoad w t e).2
    have hLs0 : 0 ≤ L s e := (G.weightedLoad w s e).2
    rw [hexp]
    have h1 : a e * (L t e * L s e + ∑ i, (if e ∈ G.uses i (t i) then (w i : ℝ) else 0) ^ 2) ≤
        a e * (L t e * (L s e + L t e)) := by
      apply mul_le_mul_of_nonneg_left _ (ha e)
      nlinarith
    have h2 : a e * (L t e * (L s e + L t e)) ≤
        a e * (smoothLambda * L t e ^ 2 + smoothMu * L s e ^ 2) :=
      mul_le_mul_of_nonneg_left hsm (ha e)
    have h3 : b e * L t e ≤ smoothLambda * (b e * L t e) := by
      have := one_le_smoothLambda
      nlinarith [mul_nonneg (hb e) hLt0]
    nlinarith
  calc ∑ i, G.weightedCost w latency i (Function.update s i (t i))
      ≤ ∑ i, ∑ e, (if e ∈ G.uses i (t i) then (w i : ℝ) * (a e * (L s e + w i) + b e) else 0) :=
        sum_le_sum fun i _ => hdev i
    _ = ∑ e, ∑ i, (if e ∈ G.uses i (t i) then (w i : ℝ) * (a e * (L s e + w i) + b e) else 0) :=
        sum_comm
    _ ≤ ∑ e, (smoothLambda * (a e * L t e ^ 2 + b e * L t e) + smoothMu * (a e * L s e ^ 2)) :=
        sum_le_sum fun e _ => hres e
    _ ≤ smoothLambda * socialCost (G.weightedCost w latency) t +
        smoothMu * socialCost (G.weightedCost w latency) s := by
      rw [socialCost_eq, socialCost_eq, weightedSocialCost_affine G w hlat,
        weightedSocialCost_affine G w hlat, sum_add_distrib, ← mul_sum, ← mul_sum]
      have : ∑ e, a e * L s e ^ 2 ≤ ∑ e, (a e * L s e ^ 2 + b e * L s e) :=
        sum_le_sum fun e _ => le_add_of_nonneg_right
          (mul_nonneg (hb e) (G.weightedLoad w s e).2)
      have := smoothMu_nonneg
      nlinarith

omit [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] in
-- Pure Nash equilibria cost at most `(3 + √5)/2` times any profile.
theorem weightedSocialCost_le_of_isPureNash (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e x, latency e x = a e * x + b e) {s : ∀ i, S i}
    (hs : IsPureNash (G.weightedCost w latency) s) (t : ∀ i, S i) :
    G.weightedSocialCost w latency s ≤ (3 + √5) / 2 * G.weightedSocialCost w latency t := by
  have hsm := isSmooth_of_affine G w ha hb hlat s t
  have hne : socialCost (G.weightedCost w latency) s ≤
      ∑ i, G.weightedCost w latency i (Function.update s i (t i)) :=
    sum_le_sum fun i _ => hs i (t i)
  rw [← socialCost_eq, ← socialCost_eq, ← smoothLambda_div, div_mul_eq_mul_div,
    le_div_iff₀ (by linarith [smoothMu_lt_one])]
  linarith

omit [∀ i, DecidableEq (S i)] in
-- Coarse correlated equilibria cost at most `(3 + √5)/2` times any profile, in expectation.
theorem expected_weightedSocialCost_le_of_isCoarseCorrelatedEq (ha : ∀ e, 0 ≤ a e)
    (hb : ∀ e, 0 ≤ b e) (hlat : ∀ e x, latency e x = a e * x + b e) {σ : (∀ i, S i) → ℝ}
    (hσ : IsCoarseCorrelatedEq (G.weightedCost w latency) σ 0) (t : ∀ i, S i) :
    ∑ s, σ s * G.weightedSocialCost w latency s ≤
      (3 + √5) / 2 * G.weightedSocialCost w latency t := by
  have h := (isSmooth_of_affine G w ha hb hlat).expected_socialCost_le hσ t
  simp only [mul_zero, add_zero] at h
  simp only [← socialCost_eq]
  rw [← smoothLambda_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith [smoothMu_lt_one])]
  linarith

end Smooth

/-! ### Mixed equilibria give coarse correlated equilibria -/

section Mixed

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

-- The weights of a mixed strategy sum to `1`.
private theorem sum_weights {α : Type*} [Fintype α] (σ : StdSimplex ℝ α) :
    ∑ b, σ.weights b = 1 := by
  simp

omit [∀ i, DecidableEq (S i)] in
-- The product of independent mixed strategies is a probability distribution on profiles.
theorem isDistribution_prod (σ : ∀ i, StdSimplex ℝ (S i)) :
    IsDistribution fun s : (∀ i, S i) => ∏ i, (σ i).weights (s i) := by
  refine ⟨fun s => prod_nonneg fun i _ => (σ i).nonneg (s i), ?_⟩
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  exact prod_eq_one fun i _ => sum_weights (σ i)

-- The expected value of `f` after player `i` switches to `a`, with the others mixing according to
-- `x`, as a sum over the profiles in which `i` plays `a`.
private theorem sum_prod_mul_update (x : ∀ j, S j → ℝ) (i : ι) (hx : ∑ b, x i b = 1)
    (f : (∀ j, S j) → ℝ) (a : S i) :
    ∑ s, (∏ j, x j (s j)) * f (Function.update s i a) =
      ∑ s ∈ univ.filter (fun s : ∀ j, S j => s i = a), f s * ∏ j ∈ univ.erase i, x j (s j) := by
  rw [← sum_fiberwise_of_maps_to (g := fun s => Function.update s i a)
    (t := univ.filter fun s : ∀ j, S j => s i = a) (fun s _ => by simp)]
  refine sum_congr rfl fun t ht => ?_
  have hta : t i = a := (mem_filter.1 ht).2
  have hfib : ∑ s ∈ univ.filter (fun s : ∀ j, S j => Function.update s i a = t),
      ∏ j, x j (s j) = ∑ b, ∏ j, x j (Function.update t i b j) := by
    refine sum_nbij' (fun s => s i) (fun b => Function.update t i b) (fun _ _ => mem_univ _)
      (fun b _ => ?_) (fun s hs => ?_) (fun b _ => Function.update_self _ _ _) (fun s hs => ?_)
    · simp only [mem_filter, mem_univ, true_and, Function.update_idem]
      rw [← hta, Function.update_eq_self]
    · have hs' := (mem_filter.1 hs).2
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj, ← hs', Function.update_of_ne hj]
    · have hs' := (mem_filter.1 hs).2
      congr 1
      funext j
      congr 1
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj, ← hs', Function.update_of_ne hj]
  calc ∑ s ∈ univ.filter (fun s : ∀ j, S j => Function.update s i a = t),
        (∏ j, x j (s j)) * f (Function.update s i a)
      = (∑ s ∈ univ.filter (fun s : ∀ j, S j => Function.update s i a = t), ∏ j, x j (s j)) *
          f t := by
        rw [sum_mul]
        exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]
    _ = (∑ b, x i b * ∏ j ∈ univ.erase i, x j (t j)) * f t := by
        rw [hfib]
        congr 1
        refine sum_congr rfl fun b _ => ?_
        rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
        congr 1
        exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    _ = f t * ∏ j ∈ univ.erase i, x j (t j) := by rw [← sum_mul, hx, one_mul, mul_comm]

-- The product of the strategies of a mixed Nash equilibrium is a coarse correlated equilibrium.
theorem isCoarseCorrelatedEq_prod {c : ι → (∀ i, S i) → ℝ} {σ : ∀ i, StdSimplex ℝ (S i)}
    (hσ : IsMixedNash (fun i s => -c i s) σ) :
    IsCoarseCorrelatedEq c (fun s => ∏ i, (σ i).weights (s i)) 0 := by
  refine ⟨isDistribution_prod σ, fun i a => ?_⟩
  have h := (isMixedNash_neg_iff_costPolynomial_le c σ).1 hσ i a
  rw [eval_costPolynomial_none_eq_sum c (fun j b => (σ j).weights b),
    eval_costPolynomial_some_eq_sum c (fun j b => (σ j).weights b)] at h
  rw [add_zero, sum_prod_mul_update (fun j b => (σ j).weights b) i (sum_weights (σ i)) (c i) a]
  convert h using 1
  · exact sum_congr rfl fun s _ => mul_comm _ _
  · exact sum_congr (by ext; simp) fun _ _ => rfl

end Mixed

/-! ### The tight instance -/

section Tight

open Real

-- The arcs of the network of Awerbuch, Azar and Epstein.
inductive Arc
  | uv | uw | vw | wv | vu | wu
  deriving DecidableEq

-- There are finitely many arcs.
instance : Fintype Arc :=
  ⟨{.uv, .uw, .vw, .wv, .vu, .wu}, fun e => by cases e <;> simp⟩

private theorem sum_arc (f : Arc → ℝ) :
    ∑ e, f e = f .uv + f .uw + f .vw + f .wv + f .vu + f .wu := by
  change ∑ e ∈ {Arc.uv, .uw, .vw, .wv, .vu, .wu}, f e = _
  simp [add_assoc]

-- The routes: player `0` from `U` to `V`, player `1` from `U` to `W`, player `2` from `V` to `W`
-- and player `3` from `W` to `V`, each by its arc (`false`) or its two-arc path (`true`).
def aaeRoute : Fin 4 → Bool → Finset Arc
  | 0, false => {.uv}
  | 0, true => {.uw, .wv}
  | 1, false => {.uw}
  | 1, true => {.uv, .vw}
  | 2, false => {.vw}
  | 2, true => {.vu, .uw}
  | 3, false => {.wv}
  | 3, true => {.wu, .uv}

-- The congestion game of the routes; its unweighted delays are not used.
def aaeGame : CongestionGame (Fin 4) Arc (fun _ => Bool) where
  uses := aaeRoute
  delay _ _ := 0

-- The weights `p, p, 1, 1`.
def aaeWeight (p : ℝ≥0) : Fin 4 → ℝ≥0 := ![p, p, 1, 1]

-- The golden ratio, as a nonnegative real.
noncomputable def goldenWeight : ℝ≥0 := ⟨goldenRatio, goldenRatio_pos.le⟩

-- The slopes: `1` on the arcs `UV`, `UW`, `VW`, `WV` and `0` on `VU`, `WU`.
def aaeSlope : Arc → ℝ
  | .vu => 0
  | .wu => 0
  | _ => 1

-- The latencies `x` and `0`.
noncomputable def aaeLatency (e : Arc) (x : ℝ≥0) : ℝ := aaeSlope e * x

-- All players use their arcs.
def aaeDirect : ∀ _ : Fin 4, Bool := fun _ => false

-- All players use their two-arc paths.
def aaeTwoHop : ∀ _ : Fin 4, Bool := fun _ => true

private theorem coe_aaeWeight_zero (p : ℝ≥0) : (aaeWeight p 0 : ℝ) = p := rfl
private theorem coe_aaeWeight_one (p : ℝ≥0) : (aaeWeight p 1 : ℝ) = p := rfl
private theorem coe_aaeWeight_two (p : ℝ≥0) : (aaeWeight p 2 : ℝ) = 1 := rfl
private theorem coe_aaeWeight_three (p : ℝ≥0) : (aaeWeight p 3 : ℝ) = 1 := rfl
private theorem coe_goldenWeight : (goldenWeight : ℝ) = goldenRatio := rfl

private theorem aaeLoad (p : ℝ≥0) (t : ∀ _ : Fin 4, Bool) (e : Arc) :
    (aaeGame.weightedLoad (aaeWeight p) t e : ℝ) =
      (if e ∈ aaeRoute 0 (t 0) then (p : ℝ) else 0) +
        (if e ∈ aaeRoute 1 (t 1) then (p : ℝ) else 0) +
          (if e ∈ aaeRoute 2 (t 2) then 1 else 0) + (if e ∈ aaeRoute 3 (t 3) then 1 else 0) := by
  rw [coe_weightedLoad, Fin.sum_univ_four]
  rfl

-- The social cost of a profile.
private theorem aaeSocialCost (p : ℝ≥0) (t : ∀ _ : Fin 4, Bool) :
    aaeGame.weightedSocialCost (aaeWeight p) aaeLatency t =
      ∑ e, aaeSlope e * (aaeGame.weightedLoad (aaeWeight p) t e : ℝ) ^ 2 := by
  rw [CongestionGame.weightedSocialCost_eq_sum_resources]
  exact sum_congr rfl fun e _ => by rw [aaeLatency]; ring

-- The cost of a player.
private theorem aaeCost (p : ℝ≥0) (i : Fin 4) (t : ∀ _ : Fin 4, Bool) :
    aaeGame.weightedCost (aaeWeight p) aaeLatency i t =
      (aaeWeight p i : ℝ) * ∑ e ∈ aaeRoute i (t i),
        aaeSlope e * (aaeGame.weightedLoad (aaeWeight p) t e : ℝ) := rfl

private theorem sqrt5_bounds : (2.23 : ℝ) < √5 ∧ √5 < 2.24 := by
  constructor
  · rw [show (2.23 : ℝ) = √(2.23 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2.24 : ℝ) = √(2.24 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

-- Evaluate the membership tests and close a numeric goal in `√5`.
local macro "aae_num" : tactic => `(tactic| (
  simp only [aaeRoute, aaeSlope, mem_insert, mem_singleton, reduceCtorEq, or_false, false_or,
    or_true, true_or, or_self, ↓reduceIte, add_zero, zero_add, mul_zero, zero_mul, mul_one,
    one_mul, sum_insert, sum_singleton, not_false_eq_true, coe_goldenWeight, NNReal.coe_one,
    goldenRatio] at * <;>
  (try ring_nf) <;>
  nlinarith [sqrt5_sq, sqrt5_bounds.1, sqrt5_bounds.2]))

-- For the weights `φ, φ, 1, 1`, every profile costs at least as much as all players on their arcs.
theorem aaeSocialCost_direct_le_golden (t : ∀ _ : Fin 4, Bool) :
    aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeDirect ≤
      aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency t := by
  rw [aaeSocialCost, aaeSocialCost, sum_arc, sum_arc]
  simp only [aaeLoad, aaeDirect]
  rcases h0 : t 0 <;> rcases h1 : t 1 <;> rcases h2 : t 2 <;> rcases h3 : t 3 <;> aae_num

-- For unit weights, every profile costs at least as much as all players on their arcs.
theorem aaeSocialCost_direct_le_one (t : ∀ _ : Fin 4, Bool) :
    aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeDirect ≤
      aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency t := by
  rw [aaeSocialCost, aaeSocialCost, sum_arc, sum_arc]
  simp only [aaeLoad, aaeDirect]
  rcases h0 : t 0 <;> rcases h1 : t 1 <;> rcases h2 : t 2 <;> rcases h3 : t 3 <;> aae_num

-- For the weights `φ, φ, 1, 1`, all players on their two-arc paths is a pure Nash equilibrium.
theorem isPureNash_aaeTwoHop_golden :
    IsPureNash (aaeGame.weightedCost (aaeWeight goldenWeight) aaeLatency) aaeTwoHop := by
  intro i x
  cases x
  · rw [aaeCost, aaeCost]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, aaeLoad, aaeTwoHop,
        Function.update_self, Function.update_apply, coe_aaeWeight_zero, coe_aaeWeight_one,
        coe_aaeWeight_two, coe_aaeWeight_three, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      aae_num
  · rw [show Function.update aaeTwoHop i true = aaeTwoHop from
      Function.update_eq_self i aaeTwoHop]

-- For unit weights, all players on their two-arc paths is a pure Nash equilibrium.
theorem isPureNash_aaeTwoHop_one :
    IsPureNash (aaeGame.weightedCost (aaeWeight 1) aaeLatency) aaeTwoHop := by
  intro i x
  cases x
  · rw [aaeCost, aaeCost]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, aaeLoad, aaeTwoHop,
        Function.update_self, Function.update_apply, coe_aaeWeight_zero, coe_aaeWeight_one,
        coe_aaeWeight_two, coe_aaeWeight_three, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      aae_num
  · rw [show Function.update aaeTwoHop i true = aaeTwoHop from
      Function.update_eq_self i aaeTwoHop]

-- For the weights `φ, φ, 1, 1`, the equilibrium costs `(3 + √5)/2` times the optimum.
theorem aaeSocialCost_twoHop_eq_golden :
    aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeTwoHop =
      (3 + √5) / 2 * aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeDirect := by
  rw [aaeSocialCost, aaeSocialCost, sum_arc, sum_arc]
  simp only [aaeLoad, aaeDirect, aaeTwoHop]
  have h5 := sqrt5_sq
  have h3 : √5 ^ 3 = 5 * √5 := by rw [show √5 ^ 3 = √5 ^ 2 * √5 by ring, h5]
  simp only [aaeRoute, aaeSlope, mem_insert, mem_singleton, reduceCtorEq, or_false, or_true,
    or_self, ↓reduceIte, add_zero, zero_add, zero_mul, one_mul, coe_goldenWeight, goldenRatio]
  ring_nf
  rw [h5, h3]
  ring

-- For unit weights, the equilibrium costs `5/2` times the optimum.
theorem aaeSocialCost_twoHop_eq_one :
    aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeTwoHop =
      5 / 2 * aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeDirect := by
  rw [aaeSocialCost, aaeSocialCost, sum_arc, sum_arc]
  simp only [aaeLoad, aaeDirect, aaeTwoHop]
  simp only [aaeRoute, aaeSlope, mem_insert, mem_singleton, reduceCtorEq, or_false, or_true,
    or_self, ↓reduceIte, add_zero, zero_add, zero_mul, one_mul, NNReal.coe_one]
  norm_num

end Tight

/-! ### Unit weights -/

section Unit

variable {ι R : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
  (G : CongestionGame ι R S) {a b : R → ℝ} {latency : R → ℝ≥0 → ℝ}

-- With unit weights, pure Nash equilibria cost at most `5/2` times any profile.
theorem weightedSocialCost_one_le_of_isPureNash (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e x, latency e x = a e * x + b e) {s : ∀ i, S i}
    (hs : IsPureNash (G.weightedCost (fun _ => 1) latency) s) (t : ∀ i, S i) :
    G.weightedSocialCost (fun _ => 1) latency s ≤
      5 / 2 * G.weightedSocialCost (fun _ => 1) latency t := by
  -- the unweighted game with the latencies at natural loads as delays
  let G' : CongestionGame ι R S := ⟨G.uses, fun e n => latency e n⟩
  have hcost : G.weightedCost (fun _ => 1) latency = G'.cost := funext fun i => funext fun s =>
    CongestionGame.weightedCost_one G' latency (fun _ _ => rfl) i s
  have hsoc : ∀ s, G.weightedSocialCost (fun _ => 1) latency s = socialCost G'.cost s := fun s =>
    CongestionGame.weightedSocialCost_one G' latency (fun _ _ => rfl) s
  rw [hsoc, hsoc]
  rw [hcost] at hs
  exact AffineCongestionGame.socialCost_le_of_isPureNash_of_affine G' ha hb
    (fun e n => by simp [G', hlat]) hs t

end Unit

/-! ### The theorem -/

section Theorem

variable {ι R : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)] [Fintype R] [DecidableEq R]

/-- **Price of anarchy $(3 + \sqrt5)/2$ for weighted affine congestion games.** Consider a weighted
atomic congestion game with finitely many players and resources: player $i$ has a weight $w_i \ge 0$
and a finite set of strategies, each selecting a set of resources; the load $L_e(s)$ of a resource
$e$ at a profile $s$ is the total weight of the players using it, player $i$ pays
$w_i \sum_{e \in s_i} \ell_e(L_e(s))$, and the social cost is
$C(s) = \sum_e L_e(s)\, \ell_e(L_e(s))$. Suppose every latency is affine, $\ell_e(x) = a_e x + b_e$
with $a_e, b_e \ge 0$. Then
1. the game is $(\lambda, \mu)$-smooth with $\lambda = (5 + \sqrt5)/4$ and $\mu = (\sqrt5 - 1)/4$:
   $\sum_i c_i(t_i, s_{-i}) \le \lambda\, C(t) + \mu\, C(s)$ for all profiles $s$ and $t$, where
   $c_i$ is player $i$'s cost; here $\mu < 1$ and
   $\lambda / (1 - \mu) = (3 + \sqrt5)/2 = \varphi^2$, with $\varphi$ the golden ratio;
2. every pure Nash equilibrium $s$ has $C(s) \le \frac{3 + \sqrt5}{2}\, C(t)$ for every profile $t$;
3. every mixed Nash equilibrium, with the profile drawn from the product of the players' mixed
   strategies, has expected social cost at most $\frac{3 + \sqrt5}{2}\, C(t)$ for every profile $t$;
   and so has every coarse correlated equilibrium;
4. the bound $(3 + \sqrt5)/2$ is attained: in the network with vertices $U$, $V$, $W$, arcs $UV$,
   $UW$, $VW$, $WV$ of latency $x$ and arcs $VU$, $WU$ of latency $0$, let four players of weights
   $\varphi$, $\varphi$, $1$, $1$ route from $U$ to $V$, from $U$ to $W$, from $V$ to $W$ and from
   $W$ to $V$, each by its arc or by its two-arc path. Then all players using their arcs is a
   profile of least social cost, and all players using their two-arc paths is a pure Nash
   equilibrium whose social cost is $\frac{3 + \sqrt5}{2}$ times that least cost;
5. with unit weights the bound is $5/2$: every pure Nash equilibrium $s$ then has
   $C(s) \le \frac52\, C(t)$ for every profile $t$, and in the same network with four players of
   weight $1$, all players using their arcs is a profile of least social cost and all players using
   their two-arc paths is a pure Nash equilibrium whose social cost is $5/2$ times that least cost.

Source's version: the first source's Theorems 3.1 and 3.3 state the upper bound $(3 + \sqrt5)/2$ for
pure and for mixed strategies, with latencies $a_e x + b_e$ and weighted demands; its Theorem 3.4
gives the weighted instance, and its Theorems 3.2 and 3.5 give the bound $5/2$ for unweighted
demands and pure strategies, with the same network. The second source's Theorem 18.23 states the
bound $(3 + \sqrt5)/2$ for atomic instances with affine cost functions, in which each player routes
its own amount of traffic; its Example 18.6 is the unweighted instance, and its Exercise 18.2(a)
asks to modify the players' weights there so that the price of anarchy is $(3 + \sqrt5)/2$. The
smoothness parameters, and the bound for coarse correlated equilibria, are derived here.

Source: Baruch Awerbuch, Yossi Azar and Amir Epstein, "The Price of Routing Unsplittable Flow",
*SIAM Journal on Computing* 42(1) (2013), 160–177 (preliminary version in STOC 2005), Theorems 3.1
to 3.5 (numbering of the authors' full version, the version read); Tim Roughgarden, "Routing
Games", in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 18, Example 18.6,
Theorem 18.23 and Exercise 18.2(a). -/
theorem weighted_affine_priceOfAnarchy (G : CongestionGame ι R S) (w : ι → ℝ≥0)
    {a b : R → ℝ} {latency : R → ℝ≥0 → ℝ} (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e x, latency e x = a e * x + b e) :
    (IsSmooth (G.weightedCost w latency) ((5 + √5) / 4) ((√5 - 1) / 4) ∧ (√5 - 1) / 4 < 1 ∧
      (5 + √5) / 4 / (1 - (√5 - 1) / 4) = (3 + √5) / 2) ∧
    (∀ s, IsPureNash (G.weightedCost w latency) s → ∀ t,
      G.weightedSocialCost w latency s ≤ (3 + √5) / 2 * G.weightedSocialCost w latency t) ∧
    (∀ σ : ∀ i, StdSimplex ℝ (S i), IsMixedNash (fun i s => -G.weightedCost w latency i s) σ →
      ∀ t, ∑ s, (∏ i, (σ i).weights (s i)) * G.weightedSocialCost w latency s ≤
        (3 + √5) / 2 * G.weightedSocialCost w latency t) ∧
    (∀ μ : (∀ i, S i) → ℝ, IsCoarseCorrelatedEq (G.weightedCost w latency) μ 0 → ∀ t,
      ∑ s, μ s * G.weightedSocialCost w latency s ≤
        (3 + √5) / 2 * G.weightedSocialCost w latency t) ∧
    ((∀ t, aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeDirect ≤
        aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency t) ∧
      IsPureNash (aaeGame.weightedCost (aaeWeight goldenWeight) aaeLatency) aaeTwoHop ∧
      aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeTwoHop =
        (3 + √5) / 2 * aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeDirect) ∧
    ((∀ s, IsPureNash (G.weightedCost (fun _ => 1) latency) s → ∀ t,
      G.weightedSocialCost (fun _ => 1) latency s ≤
        5 / 2 * G.weightedSocialCost (fun _ => 1) latency t) ∧
      (∀ t, aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeDirect ≤
        aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency t) ∧
      IsPureNash (aaeGame.weightedCost (aaeWeight 1) aaeLatency) aaeTwoHop ∧
      aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeTwoHop =
        5 / 2 * aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeDirect) :=
  ⟨⟨isSmooth_of_affine G w ha hb hlat, smoothMu_lt_one, smoothLambda_div⟩,
    fun _ hs t => weightedSocialCost_le_of_isPureNash G w ha hb hlat hs t,
    fun _ hσ t => expected_weightedSocialCost_le_of_isCoarseCorrelatedEq G w ha hb hlat
      (isCoarseCorrelatedEq_prod hσ) t,
    fun _ hμ t => expected_weightedSocialCost_le_of_isCoarseCorrelatedEq G w ha hb hlat hμ t,
    ⟨aaeSocialCost_direct_le_golden, isPureNash_aaeTwoHop_golden, aaeSocialCost_twoHop_eq_golden⟩,
    fun _ hs t => weightedSocialCost_one_le_of_isPureNash G ha hb hlat hs t,
    aaeSocialCost_direct_le_one, isPureNash_aaeTwoHop_one, aaeSocialCost_twoHop_eq_one⟩

end Theorem

end MathlibExt.GameTheory.WeightedAffinePoA
