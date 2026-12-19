/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.GameTheory.TwoByTwo
import Mathlib.Tactic

/-!
# Binary coordination and the information in a duplicated recommendation

A commitment to a fixed alternative before seeing a recommendation and a switch only on one
recommendation give the same gain in a two-action game. Duplicating a payoff-identical action
can change the comparison without changing any payoff at the level of physical outcomes.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 7.2.1, p. 142, gives the two-outcome coordination
game, its Nash equilibria and coordinated coin selection. Definition 7.2.3 and Remark 7.2.4,
pp. 143–144, give the private recommendation test and linear inequalities. The coarse comparison,
label-splitting extension and sharp switch gain below are derived here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SplitCoordination

open Convexity LemkeHowsonWanted TwoByTwo
open CorrelatedEquilibrium (IsCorrelatedEq switchGain)
open NoRegretDynamics (IsCoarseCorrelatedEq IsDistribution)

/-- **Cost of two-outcome coordination with named actions.**
For two players (row zero and column one) with finitely many labels each from the same set,
designate one label as baseball. All remaining labels mean opera. When the meanings differ
both payoffs are zero. Matching at opera gives row four and column one; matching at baseball
gives row one and column four. The function returns the negative of that player's payoff so
that the correlated and coarse equilibrium tests use the convention of minimizing cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, supplies the two physical actions and their payoff
pairs. The negative-cost convention and allowing multiple labels for opera are defined here. -/
def cost {n : ℕ} (ball : Fin n) (i : Fin 2) (s : Fin 2 → Fin n) : ℝ :=
  if s 0 = ball then (if s 1 = ball then (if i = 0 then -1 else -4) else 0)
  else if s 1 = ball then 0 else if i = 0 then -4 else -1

private theorem profiles {n : ℕ} (f : (Fin 2 → Fin n) → ℝ) :
    ∑ s, f s = ∑ r, ∑ c, f ![r, c] := by
  rw [← (piFinTwoEquiv fun _ => Fin n).symm.sum_comp, Fintype.sum_prod_type]; rfl

private theorem other {a b : Fin 2} (h : a ≠ b) : a = 1 - b := by
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

/-- **Binary recommendations give identical coarse and pair-switch incentive tests.**
Let a finite set of players each have exactly two actions and arbitrary real costs. For a
joint law and tolerance $e\ge0$, exact or approximate coarse obedience tests every deviation
to a fixed action before seeing a recommendation. Recommendation-specific obedience here
bounds the unconditional expected gain from switching one named action to another. These
two tests are equivalent at the same tolerance, even if a recommendation has probability zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Definition 7.2.3 and Remark 7.2.4, pp. 143–144, formulate the exact
pair-switch condition for two players. The binary equivalence for any finite player count
and a shared additive tolerance is proved here. -/
theorem binary_coarse_iff {P : Type*} [Fintype P] [DecidableEq P]
    (c : P → (P → Fin 2) → ℝ) (μ : (P → Fin 2) → ℝ) {e : ℝ} (he : 0 ≤ e) :
    IsCoarseCorrelatedEq c μ e ↔ IsCorrelatedEq c μ e := by
  have eq (i : P) (b : Fin 2) : ∑ s, μ s * switchGain c i (1 - b) b s =
      (∑ s, μ s * c i s) - ∑ s, μ s * c i (Function.update s i b) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s _
    rw [← mul_sub]; congr 1; by_cases h : s i = b
    · have hu : Function.update s i b = s := h ▸ Function.update_eq_self i s
      simp [switchGain, hu]
    · simp [switchGain, other h]
  unfold IsCorrelatedEq IsCoarseCorrelatedEq; apply and_congr_right; intro _; constructor
  · intro H i a b; by_cases h : a = b
    · subst b
      have z (s : P → Fin 2) : switchGain c i a a s = 0 := by
        by_cases h : s i = a
        · have hu : Function.update s i a = s := h ▸ Function.update_eq_self i s
          simp [switchGain, hu]
        · simp [switchGain, h]
      simpa [z] using he
    · rw [other h, eq]; linarith only [H i b]
  · intro H i b; have h := H i (1 - b) b; rw [eq] at h; linarith

local notation "baseCost" => cost (1 : Fin 2)
local notation "splitCost" => cost (2 : Fin 3)

/-- **Correlated-equilibrium polytope of the two-action coordination example.**
Write $a,b,c,d$ for the probabilities of opera–opera, opera–baseball, baseball–opera and
baseball–baseball in that order. The matched payoff pairs are $(4,1),(1,4)$, and a mismatch
pays zero. An exact correlated equilibrium is precisely a probability distribution satisfying
$b\le4a$, $4c\le d$, $4c\le a$, and $b\le4d$. These are unnormalized incentive inequalities
for private recommendations; independence of the two labels is not assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, gives this game and a shared-coin solution. Remark
7.2.4, pp. 143–144, gives general linear obedience tests. This complete specialization for
all joint laws is proved here. -/
theorem binary_region (μ : (Fin 2 → Fin 2) → ℝ) : IsCorrelatedEq baseCost μ 0 ↔ IsDistribution μ ∧
    μ ![0, 1] ≤ 4 * μ ![0, 0] ∧ 4 * μ ![1, 0] ≤ μ ![1, 1] ∧
    4 * μ ![1, 0] ≤ μ ![0, 0] ∧ μ ![0, 1] ≤ 4 * μ ![1, 1] := by
  unfold IsCorrelatedEq; apply and_congr_right; intro _; constructor
  · intro H; have h₁ := H 0 0 1; have h₂ := H 0 1 0; have h₃ := H 1 0 1; have h₄ := H 1 1 0
    norm_num [profiles, Fin.sum_univ_two, switchGain, cost, Function.update] at h₁ h₂ h₃ h₄
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ i a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [profiles, Fin.sum_univ_two, switchGain, cost, Function.update] <;> linarith

/-- **Coarse obedience after splitting the opera label.**
Each player may now select either of two labels for opera, indexed zero and one, or baseball,
indexed two. Matching opera labels need not be identical: only the physical action matters.
Matching outcomes pay $(4,1)$ at opera or $(1,4)$ at baseball; mismatches pay zero. Sum the
fine law into physical cells $a,b,c,d$ in row-major order. It is exactly coarse-obedient iff
it is a probability distribution and $b\le4a$, $4c\le d$, $4c\le a$, $b\le4d$. Thus fixed
alternatives cannot distinguish how mass within a physical cell is distributed over labels.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, gives the two-action payoffs, not extra labels or a
coarse incentive test. The split-label extension and this aggregated polytope are proved here. -/
theorem coarse_region (μ : (Fin 2 → Fin 3) → ℝ) : IsCoarseCorrelatedEq splitCost μ 0 ↔
    IsDistribution μ ∧
    μ ![0, 2] + μ ![1, 2] ≤ 4 * (μ ![0, 0] + μ ![0, 1] + μ ![1, 0] + μ ![1, 1]) ∧
    4 * (μ ![2, 0] + μ ![2, 1]) ≤ μ ![2, 2] ∧
    4 * (μ ![2, 0] + μ ![2, 1]) ≤ μ ![0, 0] + μ ![0, 1] + μ ![1, 0] + μ ![1, 1] ∧
    μ ![0, 2] + μ ![1, 2] ≤ 4 * μ ![2, 2] := by
  unfold IsCoarseCorrelatedEq; apply and_congr_right; intro _; constructor
  · intro H; have h₁ := H 0 2; have h₂ := H 0 0; have h₃ := H 1 2; have h₄ := H 1 0
    norm_num [profiles, Fin.sum_univ_three, Function.update, cost] at h₁ h₂ h₃ h₄
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ i j; fin_cases i <;> fin_cases j <;>
      norm_num [profiles, Fin.sum_univ_three, Function.update, cost] <;> linarith

/-- **Forgetting payoff-identical opera labels.**
For a joint law on three named actions per player, merge zero and one into opera (physical
index zero), and send two to baseball (physical index one). Each of the four physical cells
gets the sum of the weights of exactly those label pairs mapping to it. The linear formula
also makes sense on real arrays not assumed to be probability laws.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, uses opera and baseball as distinct actions. The
fine labels and this map back to the original outcomes are defined here. -/
def aggregate (μ : (Fin 2 → Fin 3) → ℝ) (s : Fin 2 → Fin 2) : ℝ :=
  if s 0 = 0 then
    if s 1 = 0 then μ ![0, 0] + μ ![0, 1] + μ ![1, 0] + μ ![1, 1]
    else μ ![0, 2] + μ ![1, 2]
  else if s 1 = 0 then μ ![2, 0] + μ ![2, 1] else μ ![2, 2]

/-- **Coarse obedience depends only on the merged coordination law.**
Let a probability law recommend labels zero or one for opera and two for baseball to each of
two players. The physical payoff pairs are $(4,1)$ for both at opera, $(1,4)$ for both at
baseball, and zero for a mismatch. The labeled law is an exact coarse correlated equilibrium
precisely when merging the two opera labels produces an exact correlated equilibrium of the
original two-action game. This does not assert that every such refinement is itself correlated.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, and the recommendation criterion of Definition 7.2.3,
p. 143, concern the original game. The equivalence after forgetting labels is proved here. -/
theorem coarse_iff_merged (μ : (Fin 2 → Fin 3) → ℝ) (hp : IsDistribution μ) :
    IsCoarseCorrelatedEq splitCost μ 0 ↔ IsCorrelatedEq baseCost (aggregate μ) 0 := by
  have dist : IsDistribution (aggregate μ) := by
    constructor
    · intro s; unfold aggregate; split <;> split
      · exact add_nonneg (add_nonneg (add_nonneg (hp.1 _) (hp.1 _)) (hp.1 _)) (hp.1 _)
      · exact add_nonneg (hp.1 _) (hp.1 _)
      · exact add_nonneg (hp.1 _) (hp.1 _)
      · exact hp.1 _
    · have h := hp.2; rw [profiles] at h ⊢
      norm_num [Fin.sum_univ_two, aggregate]; simp only [Fin.sum_univ_three] at h; linarith
  rw [coarse_region, binary_region]; simp [hp, dist, aggregate]

/-- **Independent equilibria of the coordination table.**
Index zero is opera and one is baseball. At coordination the two payoff pairs are $(4,1)$
and $(1,4)$ respectively, and mismatches pay zero. In independent Nash play the probabilities
of opera for row and column are exactly $(1,1)$, $(0,0)$, or $(4/5,1/5)$. All unilateral mixed
deviations are allowed; this is not the set of joint recommendation laws.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, identifies the two coordinated pure equilibria and
gives the mixed actions. Exhaustiveness of this list for the encoded table is proved here. -/
theorem independent_iff (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash (fun r c => -baseCost 0 ![r, c]) (fun r c => -baseCost 1 ![r, c]) x y ↔
      (x.weights 0 = 1 ∧ y.weights 0 = 1) ∨ (x.weights 0 = 0 ∧ y.weights 0 = 0) ∨
      (x.weights 0 = 4 / 5 ∧ y.weights 0 = 1 / 5) := by
  have h := isBimatrixNash_iff_of_crossing (fun r c => -baseCost 0 ![r, c])
    (fun r c => -baseCost 1 ![r, c]) x y
  norm_num [rowGap, colGap, cost] at h ⊢; tauto

/-- **Exact labeled obedience polytope with an additive tolerance.**
In the coordination game with two equivalent opera labels $0,1$ and a single baseball label
$2$ for each player, let $w_{rc}$ be the probability of labels $(r,c)$. Coordinated physical
payoffs are $(4,1)$ at opera and $(1,4)$ at baseball; mismatches pay zero. For tolerance
$e\ge0$, pair-switch obedience is equivalent to $w$ being nonnegative with total mass one and
each of the following six gains being at most $e$:
- row player, opera label $r\in\{0,1\}$ to baseball: $w_{r2}-4(w_{r0}+w_{r1})$, for each $r$;
- row player, baseball to opera: $4(w_{20}+w_{21})-w_{22}$;
- column player, opera label $c\in\{0,1\}$ to baseball: $4w_{2c}-(w_{0c}+w_{1c})$, for each $c$;
- column player, baseball to opera: $w_{02}+w_{12}-4w_{22}$.

A baseball signal has the same switch gain to either opera label. These are unconditional
gains of a single switch, weighted by the probability of the recommendation, not conditional
gains given a signal or gains of switching on several recommendations at once, so a
zero-probability signal imposes no conditional-probability convention.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, and Remark 7.2.4, pp. 143–144, give the base game
and the linear test for exact obedience. Splitting the labels and deriving the six bounds at
nonnegative tolerance for this extension are done here. -/
theorem labeled_region (μ : (Fin 2 → Fin 3) → ℝ) {e : ℝ} (he : 0 ≤ e) :
    IsCorrelatedEq splitCost μ e ↔ IsDistribution μ ∧
    μ ![0, 2] - 4 * (μ ![0, 0] + μ ![0, 1]) ≤ e ∧ μ ![1, 2] - 4 * (μ ![1, 0] + μ ![1, 1]) ≤ e ∧
    4 * (μ ![2, 0] + μ ![2, 1]) - μ ![2, 2] ≤ e ∧
    4 * μ ![2, 0] - (μ ![0, 0] + μ ![1, 0]) ≤ e ∧ 4 * μ ![2, 1] - (μ ![0, 1] + μ ![1, 1]) ≤ e ∧
    μ ![0, 2] + μ ![1, 2] - 4 * μ ![2, 2] ≤ e := by
  unfold IsCorrelatedEq; apply and_congr_right; intro _; constructor
  · intro H
    have a := H 0 0 2; have b := H 0 1 2; have c := H 0 2 0
    have d := H 1 0 2; have f := H 1 1 2; have g := H 1 2 0
    norm_num [profiles, Fin.sum_univ_three, Function.update, switchGain, cost] at a b c d f g
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d, f, g⟩ i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [profiles, Fin.sum_univ_three, Function.update, switchGain, cost] <;> linarith

/-- **Moving recommendation mass without changing physical outcomes.**
For every real $t$, `signal t` is the real array on label pairs with entry $1/6-t$ at $(0,0)$,
$t$ at $(1,0)$, $2/3$ at $(0,2)$, $1/6$ at $(2,2)$ and $0$ at every other pair. Its entries sum
to one for every $t$, and they are all nonnegative, so that it is a probability law, exactly
when $0\le t\le1/6$. The two players interpret both zero and one as opera and two as
baseball, so the physical recommendation probabilities do not depend on $t$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, specifies only the two physical actions. The extra
labels, probability parameter and four-cell recommendation law are defined here. -/
noncomputable def signal (t : ℝ) (s : Fin 2 → Fin 3) : ℝ :=
  if s 0 = 0 ∧ s 1 = 0 then 1 / 6 - t else if s 0 = 1 ∧ s 1 = 0 then t
  else if s 0 = 0 ∧ s 1 = 2 then 2 / 3 else if s 0 = 2 ∧ s 1 = 2 then 1 / 6 else 0

/-- **A family of exact coarse equilibria with sharp pair-switch tolerance.**
In the split-label coordination game, matching physical actions pay $(4,1)$ at opera or
$(1,4)$ at baseball. For $t\in[0,1/6]$, the law with masses $1/6-t,t,2/3,1/6$ on
$(0,0),(1,0),(0,2),(2,2)$ respectively is exactly coarse-obedient. With opera labels $0,1$
and baseball label $2$, it satisfies all unconditional pair-switch tests at tolerance $e$
if and only if $4t\le e$. In particular its physical distribution alone does not determine
whether private labeled recommendations are obedient.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, gives the physical game, not the label refinements
or a separation from coarse equilibrium. This fixed-aggregate family and its exact incentive
tolerance are proved here. -/
theorem signal_slack (t e : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 6)) :
    IsCoarseCorrelatedEq splitCost (signal t) 0 ∧
      (IsCorrelatedEq splitCost (signal t) e ↔ 4 * t ≤ e) := by
  have dist : IsDistribution (signal t) := by
    refine ⟨fun s => ?_, ?_⟩
    · unfold signal; split_ifs <;> linarith [ht.1, ht.2]
    · norm_num [profiles, Fin.sum_univ_three, signal]; ring
  have coarse : IsCoarseCorrelatedEq splitCost (signal t) 0 := by
    rw [coarse_region]; refine ⟨dist, ?_⟩; norm_num [signal]
  refine ⟨coarse, ?_⟩; constructor
  · intro H; have h := H.2 0 0 2
    norm_num [profiles, Fin.sum_univ_three, switchGain, Function.update, signal, cost] at h
    linarith
  · intro h; rw [labeled_region (signal t) (by linarith [ht.1] : 0 ≤ e)]
    refine ⟨dist, ?_⟩; norm_num [signal]
    exact ⟨by linarith, by linarith [ht.1], by linarith [ht.1], by linarith [ht.1]⟩

/-- **Sharp worst pair-switch gain under exact coarse obedience.**
Consider the two-player coordination game where labels zero and one both mean opera and two
means baseball. The matched payoff pairs are $(4,1)$ and $(1,4)$ respectively and mismatches
pay zero. Every exactly coarse-obedient law satisfies all pair-switch tests at tolerance $e$
if and only if $e\ge2/3$. This is a bound on the expected gain weighted by the probability of
the recommendation, not on the conditional gain given a rare signal. It is attained.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 7.2.1, p. 142, gives the original two-action game. The sharp bound
for coarse obedience with duplicated labels and the attaining distribution are proved here. -/
theorem uniform_slack (e : ℝ) :
    (∀ μ, IsCoarseCorrelatedEq splitCost μ 0 → IsCorrelatedEq splitCost μ e) ↔ 2 / 3 ≤ e := by
  constructor
  · intro H; have ⟨hc, he⟩ := signal_slack (1 / 6) e ⟨by norm_num, le_rfl⟩
    linarith only [he.mp (H _ hc)]
  · intro he μ h; rw [labeled_region μ (by linarith : 0 ≤ e)]
    obtain ⟨dist, h₁, h₂, h₃, h₄⟩ := (coarse_region μ).mp h
    have sum := dist.2; rw [profiles] at sum; simp only [Fin.sum_univ_three] at sum
    have n₀ := dist.1 ![0, 0]; have n₁ := dist.1 ![0, 1]; have n₂ := dist.1 ![0, 2]
    have n₃ := dist.1 ![1, 0]; have n₄ := dist.1 ![1, 1]; have n₅ := dist.1 ![1, 2]
    have n₆ := dist.1 ![2, 0]; have n₇ := dist.1 ![2, 1]; have n₈ := dist.1 ![2, 2]
    exact ⟨dist, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end MathlibExt.GameTheory.SplitCoordination
