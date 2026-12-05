/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Risk.ArrowPratt
public import MathlibExt.GameTheory.BinaryPersuasion
public import MathlibExt.GameTheory.NetworkPublicGoods
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Optimal information disclosure in a networked public-goods epidemic game

Pathak and Kulkarni model an epidemic as a public-goods game on a network: individual `k` at a
vertex of a graph `G` exerts an effort `x_k ≥ 0` at marginal cost `c`, and is safe with
probability `b(𝓔_k(x); ι)`, where `𝓔_k(x)` is the effort of its closed neighbourhood and `ι` is the
infection level, high (`true`) or low (`false`) (`Model`). A government commits to a signaling
policy `π` about the level (`MathlibExt.GameTheory.BinaryPersuasion.Policy`); after the signal,
individuals update the prior `p` by Bayes' rule to a posterior `μ` and play a Nash equilibrium of
the public-goods game with benefit `b̄_μ = μ b(·; h) + (1 - μ) b(·; l)` (`IsEquilibriumSelection`).
The unilateral effort `e*(μ)` solves `μ b'(e*; h) + (1 - μ) b'(e*; l) = c` and increases with `μ`
(`Model.IsUnilateralEffort`).

The equilibria are those of `MathlibExt.GameTheory.NetworkPublicGoods` for the unilateral effort
`e*(μ)` (`Model.IsUnilateralEffort.isNash_iff`), so the largest and the smallest expected aggregate
efforts are graph constants times `𝔼[e*]` and, when `G` has at least one vertex and some profile is
tight at `1`, the smallest expected safety is `𝔼[b(e*_{ι_S}; ι)]`
(`equilibrium_objectives`): the government's problem is Bayesian persuasion with the objective
`e*(μ)` or `b̄_μ(e*(μ))`. Their curvature is decided by the risk indices
`𝓡(b; μ) = 𝒜(Δb) - 𝒫(b̄_μ)/2` and `𝓡̃(b; μ) = 𝒜(Δb) - (𝒫(b̄_μ) + 𝒜(b̄_μ))/2`
(`Model.riskIndex`, `Model.safetyRiskIndex`): for `μ ∈ (0, 1)`, `e*''(μ) = -2 𝓡 ((Δb)'/b̄_μ'')²`
and `(b̄_μ(e*(μ)))'' = -2 c 𝓡̃ ((Δb)'/b̄_μ'')²` at `e*(μ)` (`Model.IsUnilateralEffort.deriv2_eq`,
`Model.IsUnilateralEffort.deriv2_safety_eq`).

On a graph with at least one vertex, the pessimistic safety objective equals `𝔼[b(e*_{ι_S}; ι)]`
when some profile has every closed-neighbourhood effort equal to the unilateral effort, as a
distributed equilibrium does; the statements about it assume both a vertex and such a profile
(`MathlibExt.GameTheory.NetworkPublicGoods.IsTight`).

## Main results

* `equilibrium_objectives`: Theorem 1, parts 1–3 (largest aggregate effort `α(G) 𝔼[e*]`, smallest
  `m(G) 𝔼[e*]`, worst safety `𝔼[b(e*_{ι_S}; ι)]` under the hypotheses above).
* `optimal_disclosure`: Theorem 2, parts 1–3 (no disclosure when the risk index is positive, full
  disclosure when it is negative).
* `optimal_exaggeration_downplay`: Theorem 3, parts 1–3 (exaggeration or downplay after a single
  sign change).

## References

* S. Pathak and A. A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment
  on Heterogeneous Networks", arXiv:2207.11578 (2022); published in Journal of Mathematical
  Economics 119 (2025), 103134.
* Y. Bramoullé and R. Kranton, "Public goods in networks", Journal of Economic Theory 135 (2007),
  478–494.
* E. Kamenica and M. Gentzkow, "Bayesian persuasion", American Economic Review 101 (2011),
  2590–2615.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace Domains.Biology.Epidemiology.NetworkedInformationDisclosure

open MathlibExt.GameTheory.NetworkPublicGoods MathlibExt.GameTheory.BinaryPersuasion
open MathlibExt.Economics.Risk (absoluteRiskAversion)

/-! ### The model -/

/-- **Networked public-goods epidemic game.** The infection level is high (`true`) or low
(`false`). An individual whose closed neighbourhood exerts the effort `x ≥ 0` is safe with
probability `bh x` at the high level and `bl x` at the low level, and pays `c > 0` per unit of its
own effort. Both benefit functions are three times continuously differentiable, increasing and
strictly concave on `[0, ∞)` in the form `b'' < 0`, and `bh x < bl x`.

Source: S. Pathak and A. A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic
Containment on Heterogeneous Networks", arXiv:2207.11578 (2022), Section 3.2 (the benefit
`b(𝓔_k(x); ι)`, increasing and strictly concave in effort, with `b(x; h) < b(x; l)`, and the
marginal cost `c`). -/
structure Model where
  /-- The probability of being safe at the high infection level, as a function of effort. -/
  bh : ℝ → ℝ
  /-- The probability of being safe at the low infection level, as a function of effort. -/
  bl : ℝ → ℝ
  /-- The marginal cost of effort. -/
  c : ℝ
  c_pos : 0 < c
  contDiff_bh : ContDiff ℝ 3 bh
  contDiff_bl : ContDiff ℝ 3 bl
  strictMonoOn_bh : StrictMonoOn bh (Ici 0)
  strictMonoOn_bl : StrictMonoOn bl (Ici 0)
  deriv2_bh_neg : ∀ x, 0 ≤ x → deriv^[2] bh x < 0
  deriv2_bl_neg : ∀ x, 0 ≤ x → deriv^[2] bl x < 0
  bh_lt_bl : ∀ x, 0 ≤ x → bh x < bl x

namespace Model

variable (M : Model)

/-- **Benefit at an infection level.** `M.benefit true = bh` and `M.benefit false = bl`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (the benefit
`b(·; ι)` at the infection level `ι ∈ {h, l}`). -/
def benefit : Bool → ℝ → ℝ
  | true => M.bh
  | false => M.bl

/-- **Expected benefit at a belief.** At the belief `μ` that the infection level is high, the
expected probability of being safe with effort `x` is `μ bh x + (1 - μ) bl x`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2, Eq. (6)
(the benefit `b̃(𝓔_k(x); μ_π, ι_S)` of the public-goods game played after a signal). -/
def expectedBenefit (μ x : ℝ) : ℝ :=
  μ * M.bh x + (1 - μ) * M.bl x

/-- **Unilateral effort.** A function `e` is the unilateral effort of the model when, at every
belief `μ ∈ [0, 1]`, `e μ ≥ 0` solves the first-order condition
`μ bh'(e μ) + (1 - μ) bl'(e μ) = c`, and `e` is strictly increasing in `μ` (the source's
Assumption 1). The source also assumes `c < bl'(0)` (its Assumption 2: positive unilateral effort
even when the level is known to be low); here the unilateral effort is part of the data, and no
result of this module uses that assumption.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3, Eq. (19) (the
best-response condition `μ b'(e*; h) + (1 - μ) b'(e*; l) = c`) and Section 4, Assumptions
1 and 2. -/
structure IsUnilateralEffort (e : ℝ → ℝ) : Prop where
  nonneg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ e μ
  foc : ∀ μ ∈ Icc (0 : ℝ) 1, μ * deriv M.bh (e μ) + (1 - μ) * deriv M.bl (e μ) = M.c
  strictMonoOn : StrictMonoOn e (Icc 0 1)

end Model

/-- **Equilibrium selection.** For a prior `p` of the high level and a signaling policy `π`, a
selection `σ` assigns to every signal `s` an effort profile `σ s` that is a Nash equilibrium of the
public-goods game played at the posterior after `s`, with benefit `M.expectedBenefit μₛ` and cost
`M.c`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2, Definition 1 (the Nash
equilibria `NE(ι_S; π)` of the epidemic game after the signal `ι_S`). -/
def IsEquilibriumSelection {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Model) (p : ℝ) (π : Policy) (σ : Bool → V → ℝ≥0) : Prop :=
  ∀ s, (game G (M.expectedBenefit (posterior p π s)) M.c).IsNash (σ s)

/-- **Expected aggregate effort.** `𝔼_{ι, ι_S}[∑_k x_k(ι_S)]`: the infection level `ι` follows the
prior `p`, the signal `ι_S` follows `π(· | ι)`, and the effort profile after `ι_S` is `σ ι_S`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2, Eq. (8). -/
def expectedAggregateEffort {V : Type*} [Fintype V] (p : ℝ) (π : Policy)
    (σ : Bool → V → ℝ≥0) : ℝ :=
  ∑ ω, stateProb p ω * ∑ s, π.prob s ω * aggregateEffort (σ s)

/-- **Expected probability that a random individual is safe.**
`(1/n) 𝔼_{ι, ι_S}[∑_k b(𝓔_k(x(ι_S)); ι)]` for the selection `σ`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2, Eq. (9). -/
noncomputable def expectedSafety {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Model)
    (p : ℝ) (π : Policy) (σ : Bool → V → ℝ≥0) : ℝ :=
  ∑ ω, stateProb p ω * ∑ s, π.prob s ω *
    ((Fintype.card V : ℝ)⁻¹ * ∑ k, M.benefit ω (closedEffort G (σ s) k))

/-- **Expected unilateral effort.** `𝔼_{ι, ι_S}[e*]`, the unilateral effort at the posterior after
the signal.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1 (the term
`𝔼_{ι, ι_S}[e*]`). -/
noncomputable def expectedUnilateralEffort (e : ℝ → ℝ) (p : ℝ) (π : Policy) : ℝ :=
  ∑ ω, stateProb p ω * ∑ s, π.prob s ω * e (posterior p π s)

/-- **Expected safety at the unilateral effort.** `𝔼_{ι, ι_S}[b(e*_{ι_S}; ι)]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1, part 3 (the term
`𝔼_{ι, ι_S}[b(e*_{ι_S}; ι)]`). -/
noncomputable def expectedUnilateralSafety (M : Model) (e : ℝ → ℝ) (p : ℝ) (π : Policy) : ℝ :=
  ∑ ω, stateProb p ω * ∑ s, π.prob s ω * M.benefit ω (e (posterior p π s))

namespace Model

variable (M : Model)

private lemma differentiable_iterate {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (k : ℕ) (hk : k ≤ 2) :
    Differentiable ℝ (deriv^[k] f) := by
  have h : ContDiff ℝ ((1 + k : ℕ) : WithTop ℕ∞) f := hf.of_le (by exact_mod_cast (by omega))
  exact (ContDiff.iterate_deriv' 1 k h).differentiable one_ne_zero

private lemma differentiable_bh : Differentiable ℝ M.bh :=
  differentiable_iterate M.contDiff_bh 0 (by omega)
private lemma differentiable_bl : Differentiable ℝ M.bl :=
  differentiable_iterate M.contDiff_bl 0 (by omega)
private lemma differentiable_deriv_bh : Differentiable ℝ (deriv M.bh) :=
  differentiable_iterate M.contDiff_bh 1 (by omega)
private lemma differentiable_deriv_bl : Differentiable ℝ (deriv M.bl) :=
  differentiable_iterate M.contDiff_bl 1 (by omega)
private lemma differentiable_deriv2_bh : Differentiable ℝ (deriv (deriv M.bh)) :=
  differentiable_iterate M.contDiff_bh 2 (by omega)
private lemma differentiable_deriv2_bl : Differentiable ℝ (deriv (deriv M.bl)) :=
  differentiable_iterate M.contDiff_bl 2 (by omega)

end Model

namespace Model

variable (M : Model)

private lemma hasDerivAt_expectedBenefit (μ x : ℝ) :
    HasDerivAt (M.expectedBenefit μ) (μ * deriv M.bh x + (1 - μ) * deriv M.bl x) x :=
  (((M.differentiable_bh x).hasDerivAt).const_mul μ).add
    (((M.differentiable_bl x).hasDerivAt).const_mul (1 - μ))

private lemma deriv_expectedBenefit (μ : ℝ) :
    deriv (M.expectedBenefit μ) = fun x => μ * deriv M.bh x + (1 - μ) * deriv M.bl x :=
  funext fun x => (M.hasDerivAt_expectedBenefit μ x).deriv

private lemma hasDerivAt_deriv_expectedBenefit (μ x : ℝ) :
    HasDerivAt (deriv (M.expectedBenefit μ))
      (μ * deriv (deriv M.bh) x + (1 - μ) * deriv (deriv M.bl) x) x := by
  rw [deriv_expectedBenefit]
  exact (((M.differentiable_deriv_bh x).hasDerivAt).const_mul μ).add
    (((M.differentiable_deriv_bl x).hasDerivAt).const_mul (1 - μ))

private lemma deriv2_expectedBenefit (μ : ℝ) :
    deriv (deriv (M.expectedBenefit μ)) =
      fun x => μ * deriv (deriv M.bh) x + (1 - μ) * deriv (deriv M.bl) x :=
  funext fun x => (M.hasDerivAt_deriv_expectedBenefit μ x).deriv

private lemma deriv3_expectedBenefit (μ : ℝ) :
    deriv (deriv (deriv (M.expectedBenefit μ))) =
      fun x => μ * deriv (deriv (deriv M.bh)) x + (1 - μ) * deriv (deriv (deriv M.bl)) x := by
  rw [deriv2_expectedBenefit]
  funext x
  exact ((((M.differentiable_deriv2_bh x).hasDerivAt).const_mul μ).add
    (((M.differentiable_deriv2_bl x).hasDerivAt).const_mul (1 - μ))).deriv

private lemma deriv2_expectedBenefit_neg {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    deriv (deriv (M.expectedBenefit μ)) x < 0 := by
  rw [deriv2_expectedBenefit]
  beta_reduce
  have h1 : deriv (deriv M.bh) x < 0 := M.deriv2_bh_neg x hx
  have h2 : deriv (deriv M.bl) x < 0 := M.deriv2_bl_neg x hx
  have h3 : (1 - μ) * deriv (deriv M.bl) x ≤ (1 - μ) * 0 :=
    mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 hμ.2)
  rcases eq_or_lt_of_le hμ.1 with h0 | h0
  · subst h0
    linarith
  · have h4 := mul_neg_of_pos_of_neg h0 h1
    linarith

private lemma strictConcaveOn_expectedBenefit {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    StrictConcaveOn ℝ (Ici 0) (M.expectedBenefit μ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0)
    (fun x _ => (M.hasDerivAt_expectedBenefit μ x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact M.deriv2_expectedBenefit_neg hμ (le_of_lt hx)

private lemma monotoneOn_expectedBenefit {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (M.expectedBenefit μ) (Ici 0) := by
  intro x hx y hy hxy
  have h1 := M.strictMonoOn_bh.monotoneOn hx hy hxy
  have h2 := M.strictMonoOn_bl.monotoneOn hx hy hxy
  unfold expectedBenefit
  nlinarith [hμ.1, hμ.2]

/-- **The unilateral effort maximizes the cost-adjusted benefit.** At every belief `μ ∈ [0, 1]`,
`e μ` maximizes `b̄_μ(t) - c t` over `t ≥ 0`, where `b̄_μ = M.expectedBenefit μ`: a concave
function lies below its tangent line at `e μ`, whose slope is `c` by the first-order condition.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1, Eq. (2) (the
unilateral effort, where marginal benefit equals marginal cost). -/
theorem IsUnilateralEffort.isMax {e : ℝ → ℝ} (he : M.IsUnilateralEffort e) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
    M.expectedBenefit μ t - M.c * t ≤ M.expectedBenefit μ (e μ) - M.c * e μ := by
  have hcc := (M.strictConcaveOn_expectedBenefit hμ).concaveOn
  have hd : HasDerivAt (M.expectedBenefit μ) M.c (e μ) := by
    have := M.hasDerivAt_expectedBenefit μ (e μ)
    rwa [he.foc μ hμ] at this
  have he0 := he.nonneg μ hμ
  rcases lt_trichotomy t (e μ) with hlt | heq | hgt
  · have := hcc.le_slope_of_hasDerivAt (Set.mem_Ici.2 ht) (Set.mem_Ici.2 he0) hlt hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · rw [heq]
  · have := hcc.slope_le_of_hasDerivAt (Set.mem_Ici.2 he0) (Set.mem_Ici.2 ht) hgt hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- **Nash equilibria after a signal.** At a belief `μ ∈ [0, 1]`, a profile is a Nash equilibrium
of the public-goods game with benefit `M.expectedBenefit μ` exactly when it solves the equilibrium
conditions for the unilateral effort `e μ`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2 (for every belief and
every signal a public-goods game with benefit `b̃(·; μ_π, ι_S)` is played) and Appendix A.1,
Eq. (12). -/
theorem IsUnilateralEffort.isNash_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : ℝ → ℝ} (he : M.IsUnilateralEffort e) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) (x : V → ℝ≥0) :
    (game G (M.expectedBenefit μ) M.c).IsNash x ↔ IsComplementary G (e μ).toNNReal x :=
  isNash_game_iff (M.strictConcaveOn_expectedBenefit hμ) (by
    intro t ht
    rw [Real.coe_toNNReal _ (he.nonneg μ hμ)]
    exact he.isMax M hμ t ht) x

end Model

section Objectives

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (M : Model)

omit [DecidableEq V] in
private lemma expectedAggregateEffort_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (π : Policy)
    (σ : Bool → V → ℝ≥0) :
    expectedAggregateEffort p π σ = ∑ s, signalProb p π s * aggregateEffort (σ s) := by
  rw [expectedAggregateEffort, sum_stateProb_mul_sum hp (fun s _ => aggregateEffort (σ s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma expectedUnilateralEffort_eq {e : ℝ → ℝ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (π : Policy) :
    expectedUnilateralEffort e p π = value p π e :=
  sum_stateProb_mul_sum_eq_value hp e

omit [DecidableEq V] in
private lemma expectedSafety_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (π : Policy)
    (σ : Bool → V → ℝ≥0) :
    expectedSafety G M p π σ = ∑ s, signalProb p π s * ((Fintype.card V : ℝ)⁻¹ *
      aggregateBenefit G (M.expectedBenefit (posterior p π s)) (σ s)) := by
  rw [expectedSafety, sum_stateProb_mul_sum hp
    (fun s ω => (Fintype.card V : ℝ)⁻¹ * ∑ k, M.benefit ω (closedEffort G (σ s) k))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [aggregateBenefit, Model.expectedBenefit, Model.benefit, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

private lemma expectedUnilateralSafety_eq {e : ℝ → ℝ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (π : Policy) :
    expectedUnilateralSafety M e p π =
      ∑ s, signalProb p π s * M.expectedBenefit (posterior p π s) (e (posterior p π s)) := by
  rw [expectedUnilateralSafety, sum_stateProb_mul_sum hp
    (fun s ω => M.benefit ω (e (posterior p π s)))]
  rfl

/-- **Structure of the equilibrium objectives.** Let `e` be the unilateral effort of the model,
`p ∈ [0, 1]` the prior of the high level and `π` a signaling policy, and consider equilibrium
selections `σ` (a Nash equilibrium of the public-goods game after each signal). Then:

1. the largest expected aggregate effort `𝔼_{ι, ι_S}[∑_k x_k]` over equilibrium selections is
   `α(G) 𝔼_{ι, ι_S}[e*]`, where `α(G)` is the independence number of `G`, and the specialized
   equilibrium in which a maximum independent set exerts `e*` after each signal attains it;
2. the smallest is `m(G) 𝔼_{ι, ι_S}[e*]`, where `m(G) = minAggregateEffort G` depends only on `G`,
   and every selection of distributed equilibria attains it;
3. if `G` has at least one vertex and some profile is tight at `1` (every closed-neighbourhood
   effort equal to `1`, as in a distributed equilibrium), the smallest expected probability that a
   random individual is safe is `𝔼_{ι, ι_S}[b(e*_{ι_S}; ι)]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1, parts 1–3 (part 3 with
the value attained by distributed equilibria), Lemma 1 and Lemma 2, and the proof of Theorem 1 in
Appendix A.2. -/
theorem equilibrium_objectives {e : ℝ → ℝ} (he : M.IsUnilateralEffort e) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (π : Policy) :
    IsGreatest {r | ∃ σ, IsEquilibriumSelection G M p π σ ∧ expectedAggregateEffort p π σ = r}
        (G.indepNum * expectedUnilateralEffort e p π) ∧
      (∀ S, G.IsMaximumIndepSet S →
        IsEquilibriumSelection G M p π
            (fun s => specializedProfile (e (posterior p π s)).toNNReal S) ∧
          expectedAggregateEffort p π
              (fun s => specializedProfile (e (posterior p π s)).toNNReal S) =
            G.indepNum * expectedUnilateralEffort e p π) ∧
      IsLeast {r | ∃ σ, IsEquilibriumSelection G M p π σ ∧ expectedAggregateEffort p π σ = r}
        (minAggregateEffort G * expectedUnilateralEffort e p π) ∧
      (∀ σ, IsEquilibriumSelection G M p π σ → (∀ s, IsDistributed (σ s)) →
        expectedAggregateEffort p π σ = minAggregateEffort G * expectedUnilateralEffort e p π) ∧
      (Nonempty V → (∃ y, IsTight G 1 y) →
        IsLeast {r | ∃ σ, IsEquilibriumSelection G M p π σ ∧ expectedSafety G M p π σ = r}
          (expectedUnilateralSafety M e p π)) := by
  have hpost : ∀ s, posterior p π s ∈ Icc (0 : ℝ) 1 := fun s => posterior_mem_Icc hp s
  have hcoe : ∀ s, ((e (posterior p π s)).toNNReal : ℝ) = e (posterior p π s) :=
    fun s => Real.coe_toNNReal _ (he.nonneg _ (hpost s))
  have hnash : ∀ σ, IsEquilibriumSelection G M p π σ ↔
      ∀ s, IsComplementary G (e (posterior p π s)).toNNReal (σ s) :=
    fun σ => forall_congr' fun s => he.isNash_iff M (hpost s) (σ s)
  have hw : ∀ s, 0 ≤ signalProb p π s := fun s => signalProb_nonneg hp s
  have hU : G.indepNum * expectedUnilateralEffort e p π =
      ∑ s, signalProb p π s * (G.indepNum * e (posterior p π s)) := by
    rw [expectedUnilateralEffort_eq hp, value, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hL : minAggregateEffort G * expectedUnilateralEffort e p π =
      ∑ s, signalProb p π s * (minAggregateEffort G * e (posterior p π s)) := by
    rw [expectedUnilateralEffort_eq hp, value, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  have hspec : ∀ S, G.IsMaximumIndepSet S →
      IsEquilibriumSelection G M p π
          (fun s => specializedProfile (e (posterior p π s)).toNNReal S) ∧
        expectedAggregateEffort p π
            (fun s => specializedProfile (e (posterior p π s)).toNNReal S) =
          G.indepNum * expectedUnilateralEffort e p π := by
    intro S hS
    refine ⟨(hnash _).2 fun s => (isGreatest_aggregateEffort _ hS).1, ?_⟩
    rw [expectedAggregateEffort_eq hp, hU]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(isGreatest_aggregateEffort _ hS).2.1, hcoe]
  have hmin : ∀ s, ∃ x, IsComplementary G (e (posterior p π s)).toNNReal x ∧
      aggregateEffort x = minAggregateEffort G * e (posterior p π s) := by
    intro s
    obtain ⟨⟨x, hx, hxv⟩, -⟩ := isLeast_aggregateEffort (G := G) (e (posterior p π s)).toNNReal
    exact ⟨x, hx, by rw [hxv, hcoe]⟩
  choose σmin hσmin using hmin
  refine ⟨⟨⟨_, (hspec S hS).1, (hspec S hS).2⟩, ?_⟩, hspec, ⟨⟨σmin, (hnash _).2 fun s =>
    (hσmin s).1, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [expectedAggregateEffort_eq hp, hU]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hw s)
    have := ((hnash σ).1 hσ s).aggregateEffort_le
    rwa [hcoe] at this
  · rw [expectedAggregateEffort_eq hp, hL]
    exact Finset.sum_congr rfl fun s _ => by rw [(hσmin s).2]
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [expectedAggregateEffort_eq hp, hL]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hw s)
    have := (isLeast_aggregateEffort (G := G) (e (posterior p π s)).toNNReal).2
      ⟨σ s, (hnash σ).1 hσ s, rfl⟩
    rwa [hcoe] at this
  · intro σ hσ hd
    rw [expectedAggregateEffort_eq hp, hL]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc := (hnash σ).1 hσ s
    rcases eq_or_ne (e (posterior p π s)).toNNReal 0 with h0 | h0
    · rw [h0] at hc
      have hz := hc.eq_zero
      rw [← hcoe s, h0, hz]
      simp [aggregateEffort]
    · rw [hc.aggregateEffort_eq_of_isDistributed (pos_iff_ne_zero.2 h0) (hd s), hcoe]
  · intro hV ⟨y, hy⟩
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hval : expectedUnilateralSafety M e p π =
        ∑ s, signalProb p π s * ((Fintype.card V : ℝ)⁻¹ *
        (Fintype.card V * M.expectedBenefit (posterior p π s)
          ((e (posterior p π s)).toNNReal : ℝ))) := by
      rw [expectedUnilateralSafety_eq M hp]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hcoe]
      field_simp
    have hmono : ∀ s, MonotoneOn (M.expectedBenefit (posterior p π s))
        (Ici (((e (posterior p π s)).toNNReal : ℝ≥0) : ℝ)) :=
      fun s => (M.monotoneOn_expectedBenefit (hpost s)).mono (Ici_subset_Ici.2 (by positivity))
    refine ⟨⟨fun s => (e (posterior p π s)).toNNReal • y, (hnash _).2 fun s => ?_, ?_⟩, ?_⟩
    · have := hy.smul (e (posterior p π s)).toNNReal
      rw [mul_one] at this
      exact this.isComplementary
    · rw [expectedSafety_eq G M hp, hval]
      refine Finset.sum_congr rfl fun s _ => ?_
      have := hy.smul (e (posterior p π s)).toNNReal
      rw [mul_one] at this
      rw [this.aggregateBenefit_eq]
    · rintro _ ⟨σ, hσ, rfl⟩
      rw [expectedSafety_eq G M hp, hval]
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn.le)) (hw s)
      exact ((hnash σ).1 hσ s).card_mul_le_aggregateBenefit (hmono s)

end Objectives

/-! ### Curvature of the unilateral effort -/

/-- **Coefficient of absolute prudence.** `𝒫(u)(x) = -u'''(x) / u''(x)`, computed with `deriv`;
a missing derivative is `0`, and the quotient is `0` when `u''(x) = 0`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 4.2 (the coefficient of
absolute prudence `𝒫(Q) := -Q'''/Q''`, citing Eeckhoudt, Gollier and Schneider (1995) and Maggi,
Magnani and Menegatti (2006)). -/
noncomputable def absolutePrudence (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv (deriv u)) x / deriv (deriv u) x

namespace Model

variable (M : Model)

/-- **Risk index of the aggregate-effort objective.** At the belief `μ`,
`𝓡(b; μ) = 𝒜(Δb) - 𝒫(b̄_μ)/2`, evaluated at the unilateral effort `e μ`, where
`Δb = bh - bl`, `b̄_μ = M.expectedBenefit μ`, `𝒜` is the Arrow–Pratt coefficient of absolute risk
aversion and `𝒫` the coefficient of absolute prudence.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 4.2 (the definition of
`𝓡(b; μ) := 𝒜(Δb) - 𝒫(b)/2`). -/
noncomputable def riskIndex (e : ℝ → ℝ) (μ : ℝ) : ℝ :=
  absoluteRiskAversion (fun x => M.bh x - M.bl x) (e μ) -
    absolutePrudence (M.expectedBenefit μ) (e μ) / 2

/-- **Risk index of the safety objective.** At the belief `μ`,
`𝓡̃(b; μ) = 𝒜(Δb) - (𝒫(b̄_μ) + 𝒜(b̄_μ))/2`, evaluated at the unilateral effort `e μ`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 4.2 (the definition of
`𝓡̃(b; μ) := 𝒜(Δb) - (𝒫(b) + 𝒜(b))/2`). -/
noncomputable def safetyRiskIndex (e : ℝ → ℝ) (μ : ℝ) : ℝ :=
  absoluteRiskAversion (fun x => M.bh x - M.bl x) (e μ) -
    (absolutePrudence (M.expectedBenefit μ) (e μ) +
      absoluteRiskAversion (M.expectedBenefit μ) (e μ)) / 2

variable {M} {e : ℝ → ℝ}

private lemma deriv_sub_fun :
    deriv (fun x => M.bh x - M.bl x) = fun x => deriv M.bh x - deriv M.bl x :=
  funext fun x => ((M.differentiable_bh x).hasDerivAt.sub (M.differentiable_bl x).hasDerivAt).deriv

private lemma deriv2_sub_fun : deriv (deriv (fun x => M.bh x - M.bl x)) =
    fun x => deriv (deriv M.bh) x - deriv (deriv M.bl) x := by
  rw [deriv_sub_fun]
  exact funext fun x =>
    ((M.differentiable_deriv_bh x).hasDerivAt.sub (M.differentiable_deriv_bl x).hasDerivAt).deriv

private lemma riskIndex_eq (μ : ℝ) : M.riskIndex e μ =
    -(deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ)) /
        (deriv M.bh (e μ) - deriv M.bl (e μ)) +
      (μ * deriv (deriv (deriv M.bh)) (e μ) + (1 - μ) * deriv (deriv (deriv M.bl)) (e μ)) /
        (μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ)) / 2 := by
  unfold riskIndex absoluteRiskAversion absolutePrudence
  rw [deriv2_sub_fun, deriv_sub_fun, M.deriv3_expectedBenefit, M.deriv2_expectedBenefit]
  ring

private lemma strictAntiOn_deriv {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (deriv (M.expectedBenefit ν)) (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x _ => (M.hasDerivAt_deriv_expectedBenefit ν x).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact M.deriv2_expectedBenefit_neg hν hx.le)

private lemma foc_unique (he : M.IsUnilateralEffort e) {ν x : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hfoc : ν * deriv M.bh x + (1 - ν) * deriv M.bl x = M.c) : x = e ν := by
  have h1 : deriv (M.expectedBenefit ν) x = deriv (M.expectedBenefit ν) (e ν) := by
    rw [M.deriv_expectedBenefit]
    beta_reduce
    rw [hfoc, he.foc ν hν]
  exact (strictAntiOn_deriv hν).injOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (he.nonneg ν hν)) h1

private lemma gap_pos (he : M.IsUnilateralEffort e) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    0 < deriv M.bh (e μ) - deriv M.bl (e μ) := by
  have key : ∀ ν, deriv (M.expectedBenefit ν) (e μ) =
      M.c + (ν - μ) * (deriv M.bh (e μ) - deriv M.bl (e μ)) := by
    intro ν
    rw [M.deriv_expectedBenefit]
    beta_reduce
    linear_combination he.foc μ hμ
  have hfoc : ∀ ν ∈ Icc (0 : ℝ) 1, deriv (M.expectedBenefit ν) (e ν) = M.c := by
    intro ν hν
    rw [M.deriv_expectedBenefit]
    exact he.foc ν hν
  rcases lt_or_ge μ 1 with h1 | h1
  · have hlt := he.strictMonoOn hμ ⟨zero_le_one, le_rfl⟩ h1
    have := (strictAntiOn_deriv (M := M) (ν := 1) ⟨zero_le_one, le_rfl⟩)
      (Set.mem_Ici.2 (he.nonneg μ hμ)) (Set.mem_Ici.2 (he.nonneg 1 ⟨zero_le_one, le_rfl⟩)) hlt
    rw [key 1, hfoc 1 ⟨zero_le_one, le_rfl⟩] at this
    nlinarith
  · have hμ1 : μ = 1 := le_antisymm hμ.2 h1
    subst hμ1
    have hlt := he.strictMonoOn ⟨le_rfl, zero_le_one⟩ hμ (by norm_num)
    have := (strictAntiOn_deriv (M := M) (ν := 0) ⟨le_rfl, zero_le_one⟩)
      (Set.mem_Ici.2 (he.nonneg 0 ⟨le_rfl, zero_le_one⟩)) (Set.mem_Ici.2 (he.nonneg 1 hμ)) hlt
    rw [key 0, hfoc 0 ⟨le_rfl, zero_le_one⟩] at this
    linarith

private lemma image_eq (he : M.IsUnilateralEffort e) : e '' Icc 0 1 = Icc (e 0) (e 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨he.strictMonoOn.monotoneOn h0 hμ hμ.1, he.strictMonoOn.monotoneOn hμ h1 hμ.2⟩
  · intro x hx
    have he0 := he.nonneg 0 h0
    have hx0 : 0 ≤ x := he0.trans hx.1
    have hF0 : deriv M.bl x ≤ M.c := by
      have h := (strictAntiOn_deriv (M := M) h0).antitoneOn (Set.mem_Ici.2 he0)
        (Set.mem_Ici.2 hx0) hx.1
      rw [M.deriv_expectedBenefit] at h
      have := he.foc 0 h0
      simp only [zero_mul, sub_zero, one_mul, zero_add] at h this
      linarith
    have hF1 : M.c ≤ deriv M.bh x := by
      have h := (strictAntiOn_deriv (M := M) h1).antitoneOn (Set.mem_Ici.2 hx0)
        (Set.mem_Ici.2 (he.nonneg 1 h1)) hx.2
      rw [M.deriv_expectedBenefit] at h
      have := he.foc 1 h1
      simp only [one_mul, sub_self, zero_mul, add_zero] at h this
      linarith
    rcases eq_or_lt_of_le (show 0 ≤ deriv M.bh x - deriv M.bl x by linarith) with hD | hD
    · refine ⟨0, h0, (foc_unique he h0 hx0 ?_).symm⟩
      linarith
    · have hν : (M.c - deriv M.bl x) / (deriv M.bh x - deriv M.bl x) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith)⟩
      refine ⟨_, hν, (foc_unique he hν hx0 ?_).symm⟩
      field_simp
      ring

/-- **The unilateral effort is continuous.** On `[0, 1]`, `e` is continuous: it is strictly
increasing and maps `[0, 1]` onto `[e 0, e 1]`, because every effort between `e 0` and `e 1`
solves the first-order condition at some belief.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3, Eq. (19) (the
first-order condition defining `e*(μ)`) and Assumption 1. -/
theorem IsUnilateralEffort.continuousOn (he : M.IsUnilateralEffort e) :
    ContinuousOn e (Icc 0 1) := by
  intro μ hμ
  have himg := image_eq he
  have hmono := he.strictMonoOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr : μ < 1 → ContinuousWithinAt e (Ici μ) μ := fun hμ1 =>
    continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin hmono.monotoneOn
      (mem_of_superset (Icc_mem_nhdsGE hμ1) (Icc_subset_Icc_left hμ.1)) (by
        rw [himg]
        exact mem_of_superset (Icc_mem_nhdsGE (hmono hμ h1 hμ1))
          (Icc_subset_Icc_left (hmono.monotoneOn h0 hμ hμ.1)))
  have hl : 0 < μ → ContinuousWithinAt e (Iic μ) μ := fun hμ0 =>
    continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin hmono.monotoneOn
      (mem_of_superset (Icc_mem_nhdsLE hμ0) (Icc_subset_Icc_right hμ.2)) (by
        rw [himg]
        exact mem_of_superset (Icc_mem_nhdsLE (hmono h0 hμ hμ0))
          (Icc_subset_Icc_right (hmono.monotoneOn hμ h1 hμ.2)))
  rcases eq_or_lt_of_le hμ.1 with hμ0 | hμ0
  · subst hμ0
    exact (hr (by norm_num)).mono fun x hx => hx.1
  · rcases eq_or_lt_of_le hμ.2 with hμ1 | hμ1
    · subst hμ1
      exact (hl hμ0).mono fun x hx => hx.2
    · exact ((hl hμ0).union (hr hμ1)).mono fun x _ => le_total x μ

/-- **Derivative of the unilateral effort.** At every belief `μ ∈ (0, 1)`, `e` is differentiable
with `e'(μ) = -(bh'(e μ) - bl'(e μ)) / b̄_μ''(e μ)`, by differentiating the first-order condition
`μ bh'(e μ) + (1 - μ) bl'(e μ) = c`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3, Eq. (20)
(`e*'(μ) = (b'(e*; l) - b'(e*; h)) / b''(e*)`). -/
theorem IsUnilateralEffort.hasDerivAt (he : M.IsUnilateralEffort e) {μ : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt e (-(deriv M.bh (e μ) - deriv M.bl (e μ)) /
      (μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ))) μ := by
  have hμ' : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hμ
  have hD := gap_pos he hμ'
  have hfoc := he.foc μ hμ'
  have hB2 := M.deriv2_expectedBenefit_neg hμ' (he.nonneg μ hμ')
  rw [M.deriv2_expectedBenefit] at hB2
  beta_reduce at hB2
  have hN : HasDerivAt (fun x => M.c - deriv M.bl x) (-deriv (deriv M.bl) (e μ)) (e μ) :=
    ((M.differentiable_deriv_bl (e μ)).hasDerivAt).const_sub M.c
  have hDd : HasDerivAt (fun x => deriv M.bh x - deriv M.bl x)
      (deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ)) (e μ) :=
    ((M.differentiable_deriv_bh (e μ)).hasDerivAt).sub
      ((M.differentiable_deriv_bl (e μ)).hasDerivAt)
  have hg := HasDerivAt.div hN hDd hD.ne'
  have hc : M.c - deriv M.bl (e μ) = μ * (deriv M.bh (e μ) - deriv M.bl (e μ)) := by
    linear_combination -1 * hfoc
  have hgval : (-deriv (deriv M.bl) (e μ) * (deriv M.bh (e μ) - deriv M.bl (e μ)) -
      (M.c - deriv M.bl (e μ)) * (deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ))) /
        (deriv M.bh (e μ) - deriv M.bl (e μ)) ^ 2 =
      -(μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ)) /
        (deriv M.bh (e μ) - deriv M.bl (e μ)) := by
    rw [hc]
    field_simp
    ring
  rw [hgval] at hg
  have hne : -(μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ)) /
      (deriv M.bh (e μ) - deriv M.bl (e μ)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hB2.ne) hD.ne'
  have hcont : ContinuousAt e μ := he.continuousOn.continuousAt (Icc_mem_nhds hμ.1 hμ.2)
  have hev : ∀ᶠ y in 𝓝 μ,
      (fun x => (M.c - deriv M.bl x) / (deriv M.bh x - deriv M.bl x)) (e y) = y := by
    filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with y hy
    have hy' := Ioo_subset_Icc_self hy
    have hfy := he.foc y hy'
    have hDy := gap_pos he hy'
    rw [div_eq_iff hDy.ne']
    linear_combination -1 * hfy
  have := HasDerivAt.of_local_left_inverse hcont hg hne hev
  convert this using 1
  rw [inv_div, neg_div, div_neg]

/-- The slope `-(bh' - bl')(e y) / b̄_y''(e y)` of the unilateral effort. -/
private noncomputable def slopeOf (M : Model) (e : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(deriv M.bh (e y) - deriv M.bl (e y)) /
    (y * deriv (deriv M.bh) (e y) + (1 - y) * deriv (deriv M.bl) (e y))

private lemma hasDerivAt_slopeOf (he : M.IsUnilateralEffort e) {μ : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (slopeOf M e)
      ((-((deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ)) * slopeOf M e μ) *
          (μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ)) -
        -(deriv M.bh (e μ) - deriv M.bl (e μ)) *
          ((deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ)) +
            (μ * deriv (deriv (deriv M.bh)) (e μ) +
              (1 - μ) * deriv (deriv (deriv M.bl)) (e μ)) * slopeOf M e μ)) /
        (μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ)) ^ 2) μ := by
  have hμ' : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hμ
  have he' : HasDerivAt e (slopeOf M e μ) μ := he.hasDerivAt hμ
  have hB2 := M.deriv2_expectedBenefit_neg hμ' (he.nonneg μ hμ')
  rw [M.deriv2_expectedBenefit] at hB2
  beta_reduce at hB2
  have hNum : HasDerivAt (fun y => -(deriv M.bh (e y) - deriv M.bl (e y)))
      (-((deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ)) * slopeOf M e μ)) μ := by
    have := (((M.differentiable_deriv_bh (e μ)).hasDerivAt.comp μ he').sub
      ((M.differentiable_deriv_bl (e μ)).hasDerivAt.comp μ he')).neg
    convert this using 1
    · funext y
      simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply]
    · ring
  have hDen : HasDerivAt
      (fun y => y * deriv (deriv M.bh) (e y) + (1 - y) * deriv (deriv M.bl) (e y))
      ((deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ)) +
        (μ * deriv (deriv (deriv M.bh)) (e μ) + (1 - μ) * deriv (deriv (deriv M.bl)) (e μ)) *
          slopeOf M e μ) μ := by
    have := ((hasDerivAt_id μ).mul
      ((M.differentiable_deriv2_bh (e μ)).hasDerivAt.comp μ he')).add
      (((hasDerivAt_id μ).const_sub 1).mul
        ((M.differentiable_deriv2_bl (e μ)).hasDerivAt.comp μ he'))
    convert this using 1
    · funext y
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id]
    · simp only [Function.comp_apply, id]
      ring
  exact HasDerivAt.div hNum hDen hB2.ne

/-- **Curvature of the unilateral effort.** At every belief `μ ∈ (0, 1)`,
`e''(μ) = -2 𝓡(b; μ) ((bh' - bl')(e μ) / b̄_μ''(e μ))²`; since `bh' - bl' > 0` at the unilateral
effort and `b̄_μ'' < 0`, the sign of `e''(μ)` is the opposite of the sign of `𝓡(b; μ)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3, Eq. (21) (the second
derivative `e*''(μ)`, proportional to `b'''(e*) e*' + 2 (b''(e*; h) - b''(e*; l))`) and
Eq. (22). -/
theorem IsUnilateralEffort.deriv2_eq (he : M.IsUnilateralEffort e) {μ : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    deriv^[2] e μ = -2 * M.riskIndex e μ *
      ((deriv M.bh (e μ) - deriv M.bl (e μ)) / deriv (deriv (M.expectedBenefit μ)) (e μ)) ^ 2 := by
  have hμ' : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hμ
  have hD := gap_pos he hμ'
  have hB2 := M.deriv2_expectedBenefit_neg hμ' (he.nonneg μ hμ')
  rw [M.deriv2_expectedBenefit] at hB2 ⊢
  beta_reduce at hB2 ⊢
  have hev : deriv e =ᶠ[𝓝 μ] slopeOf M e := by
    filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with y hy
    exact (he.hasDerivAt hy).deriv
  have hD' := hD.ne'
  have hB2' := hB2.ne
  change deriv (deriv e) μ = _
  rw [hev.deriv_eq, (hasDerivAt_slopeOf he hμ).deriv, riskIndex_eq, slopeOf]
  generalize μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ) = B2 at hB2' ⊢
  generalize μ * deriv (deriv (deriv M.bh)) (e μ) + (1 - μ) * deriv (deriv (deriv M.bl)) (e μ) = B3
  generalize deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ) = D1
  field_simp
  ring

private lemma safetyRiskIndex_eq (he : M.IsUnilateralEffort e) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) :
    M.safetyRiskIndex e μ = M.riskIndex e μ +
      (μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ)) / (2 * M.c) := by
  have hfoc := he.foc μ hμ
  have hA : absoluteRiskAversion (M.expectedBenefit μ) (e μ) =
      -(μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ)) / M.c := by
    unfold absoluteRiskAversion
    rw [M.deriv2_expectedBenefit, M.deriv_expectedBenefit]
    beta_reduce
    rw [hfoc]
  rw [safetyRiskIndex, riskIndex, hA]
  ring

/-- **Curvature of the safety objective.** At every belief `μ ∈ (0, 1)`, the expected probability
of being safe at the unilateral effort, `V(μ) = b̄_μ(e μ)`, has
`V''(μ) = -2 c 𝓡̃(b; μ) ((bh' - bl')(e μ) / b̄_μ''(e μ))²`, so its sign is the opposite of the
sign of `𝓡̃(b; μ)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3, Eq. (23) (the
curvature of `b(e*(μ)) = μ b(e*; h) + (1 - μ) b(e*; l)` in terms of the sign of `𝓡̃(b; μ)`). -/
theorem IsUnilateralEffort.deriv2_safety_eq (he : M.IsUnilateralEffort e) {μ : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    deriv^[2] (fun y => M.expectedBenefit y (e y)) μ = -2 * M.c * M.safetyRiskIndex e μ *
      ((deriv M.bh (e μ) - deriv M.bl (e μ)) / deriv (deriv (M.expectedBenefit μ)) (e μ)) ^ 2 := by
  have hμ' : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hμ
  have hD := gap_pos he hμ'
  have hB2 := M.deriv2_expectedBenefit_neg hμ' (he.nonneg μ hμ')
  have hc := M.c_pos
  rw [safetyRiskIndex_eq he hμ']
  rw [M.deriv2_expectedBenefit] at hB2 ⊢
  beta_reduce at hB2 ⊢
  have hV : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => M.expectedBenefit y (e y))
      (M.bh (e y) - M.bl (e y) + M.c * slopeOf M e y) y := by
    intro y hy
    have he' : HasDerivAt e (slopeOf M e y) y := he.hasDerivAt hy
    have hfy := he.foc y (Ioo_subset_Icc_self hy)
    have := ((hasDerivAt_id y).mul ((M.differentiable_bh (e y)).hasDerivAt.comp y he')).add
      (((hasDerivAt_id y).const_sub 1).mul ((M.differentiable_bl (e y)).hasDerivAt.comp y he'))
    convert this using 1
    · funext y
      simp only [Model.expectedBenefit, Pi.add_apply, Pi.mul_apply, Function.comp_apply, id]
    · simp only [Function.comp_apply, id]
      linear_combination (-slopeOf M e y) * hfy
  have hev : deriv (fun y => M.expectedBenefit y (e y)) =ᶠ[𝓝 μ]
      fun y => M.bh (e y) - M.bl (e y) + M.c * slopeOf M e y := by
    filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with y hy
    exact (hV y hy).deriv
  have he' : HasDerivAt e (slopeOf M e μ) μ := he.hasDerivAt hμ
  have hW := (((M.differentiable_bh (e μ)).hasDerivAt.comp μ he').sub
    ((M.differentiable_bl (e μ)).hasDerivAt.comp μ he')).add
    ((hasDerivAt_slopeOf he hμ).const_mul M.c)
  change deriv (deriv (fun y => M.expectedBenefit y (e y))) μ = _
  rw [hev.deriv_eq, show (fun y => M.bh (e y) - M.bl (e y) + M.c * slopeOf M e y) =
    (M.bh ∘ e - M.bl ∘ e + fun y => M.c * slopeOf M e y) from rfl, hW.deriv, riskIndex_eq, slopeOf]
  have hD' := hD.ne'
  have hB2' := hB2.ne
  have hc' := hc.ne'
  generalize μ * deriv (deriv M.bh) (e μ) + (1 - μ) * deriv (deriv M.bl) (e μ) = B2 at hB2' ⊢
  generalize μ * deriv (deriv (deriv M.bh)) (e μ) + (1 - μ) * deriv (deriv (deriv M.bl)) (e μ) = B3
  generalize deriv (deriv M.bh) (e μ) - deriv (deriv M.bl) (e μ) = D1
  field_simp
  ring

/-- **Continuity of the safety objective.** `μ ↦ b̄_μ(e μ)` is continuous on `[0, 1]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3 (the reduced objective
`b(e*(μ))`). -/
theorem IsUnilateralEffort.continuousOn_safety (he : M.IsUnilateralEffort e) :
    ContinuousOn (fun y => M.expectedBenefit y (e y)) (Icc 0 1) := by
  unfold expectedBenefit
  have h1 := M.differentiable_bh.continuous.comp_continuousOn he.continuousOn
  have h2 := M.differentiable_bl.continuous.comp_continuousOn he.continuousOn
  exact (continuousOn_id.mul h1).add ((continuousOn_const.sub continuousOn_id).mul h2)

private lemma mem_Ioo_of_subset {a b μ : ℝ} (hab : Icc a b ⊆ Icc 0 1) (hμ : μ ∈ Ioo a b) :
    μ ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_lt (hab ⟨le_rfl, (hμ.1.trans hμ.2).le⟩).1 hμ.1,
    lt_of_lt_of_le hμ.2 (hab ⟨(hμ.1.trans hμ.2).le, le_rfl⟩).2⟩

private lemma sq_ratio_pos (he : M.IsUnilateralEffort e) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    0 < ((deriv M.bh (e μ) - deriv M.bl (e μ)) / deriv (deriv (M.expectedBenefit μ)) (e μ)) ^ 2 :=
  lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (div_ne_zero (gap_pos he hμ).ne'
    (M.deriv2_expectedBenefit_neg hμ (he.nonneg μ hμ)).ne)))

/-- **The sign of the risk index decides the curvature of the unilateral effort.** On an interval
`[a, b] ⊆ [0, 1]`, if `𝓡(b; μ) > 0` for every `μ ∈ (a, b)`, the unilateral effort is strictly
concave on `[a, b]`; if `𝓡(b; μ) < 0` for every `μ ∈ (a, b)`, it is strictly convex there.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3, Eq. (22) (`e*(μ)` is
strictly convex where `𝓡(b; μ) < 0` and strictly concave where `𝓡(b; μ) > 0`). -/
theorem IsUnilateralEffort.strictConcaveOn_strictConvexOn (he : M.IsUnilateralEffort e)
    {a b : ℝ} (hab : Icc a b ⊆ Icc 0 1) :
    ((∀ μ ∈ Ioo a b, 0 < M.riskIndex e μ) → StrictConcaveOn ℝ (Icc a b) e) ∧
      ((∀ μ ∈ Ioo a b, M.riskIndex e μ < 0) → StrictConvexOn ℝ (Icc a b) e) := by
  refine ⟨fun hR => strictConcaveOn_of_deriv2_neg (convex_Icc a b) (he.continuousOn.mono hab)
    fun μ hμ => ?_, fun hR => strictConvexOn_of_deriv2_pos (convex_Icc a b)
    (he.continuousOn.mono hab) fun μ hμ => ?_⟩
  · rw [interior_Icc] at hμ
    have hμ' := mem_Ioo_of_subset hab hμ
    rw [he.deriv2_eq hμ']
    have := sq_ratio_pos he (Ioo_subset_Icc_self hμ')
    nlinarith [hR μ hμ]
  · rw [interior_Icc] at hμ
    have hμ' := mem_Ioo_of_subset hab hμ
    rw [he.deriv2_eq hμ']
    have := sq_ratio_pos he (Ioo_subset_Icc_self hμ')
    nlinarith [hR μ hμ]

/-- **The sign of the safety risk index decides the curvature of the safety objective.** On an
interval `[a, b] ⊆ [0, 1]`, if `𝓡̃(b; μ) > 0` for every `μ ∈ (a, b)`, `μ ↦ b̄_μ(e μ)` is strictly
concave on `[a, b]`; if `𝓡̃(b; μ) < 0` for every `μ ∈ (a, b)`, it is strictly convex there.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.3, Eq. (23). -/
theorem IsUnilateralEffort.strictConcaveOn_strictConvexOn_safety (he : M.IsUnilateralEffort e)
    {a b : ℝ} (hab : Icc a b ⊆ Icc 0 1) :
    ((∀ μ ∈ Ioo a b, 0 < M.safetyRiskIndex e μ) →
        StrictConcaveOn ℝ (Icc a b) (fun y => M.expectedBenefit y (e y))) ∧
      ((∀ μ ∈ Ioo a b, M.safetyRiskIndex e μ < 0) →
        StrictConvexOn ℝ (Icc a b) (fun y => M.expectedBenefit y (e y))) := by
  have hc := M.c_pos
  refine ⟨fun hR => strictConcaveOn_of_deriv2_neg (convex_Icc a b)
    (he.continuousOn_safety.mono hab) fun μ hμ => ?_, fun hR => strictConvexOn_of_deriv2_pos
    (convex_Icc a b) (he.continuousOn_safety.mono hab) fun μ hμ => ?_⟩
  · rw [interior_Icc] at hμ
    have hμ' := mem_Ioo_of_subset hab hμ
    rw [he.deriv2_safety_eq hμ']
    have := sq_ratio_pos he (Ioo_subset_Icc_self hμ')
    have h2 : 0 < M.c * M.safetyRiskIndex e μ := mul_pos hc (hR μ hμ)
    nlinarith
  · rw [interior_Icc] at hμ
    have hμ' := mem_Ioo_of_subset hab hμ
    rw [he.deriv2_safety_eq hμ']
    have := sq_ratio_pos he (Ioo_subset_Icc_self hμ')
    have h2 : M.c * M.safetyRiskIndex e μ < 0 := mul_neg_of_pos_of_neg hc (hR μ hμ)
    nlinarith

end Model

/-! ### Optimal signaling policies -/

section Government

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (M : Model)

/-- **Value of a policy for an optimistic government maximizing aggregate effort.** The largest
expected aggregate effort over equilibrium selections under the policy `π`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2, Definition 2 (the
optimistic Stackelberg equilibrium, `max_{x* ∈ NE} 𝒪(x*; π)`) with the objective (8). -/
noncomputable def optimisticEffortValue (p : ℝ) (π : Policy) : ℝ :=
  sSup {r | ∃ σ, IsEquilibriumSelection G M p π σ ∧ expectedAggregateEffort p π σ = r}

/-- **Value of a policy for a pessimistic government maximizing aggregate effort.** The smallest
expected aggregate effort over equilibrium selections under the policy `π`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2, Definition 3 (the
pessimistic Stackelberg equilibrium, `min_{x* ∈ NE} 𝒪(x*; π)`) with the objective (8). -/
noncomputable def pessimisticEffortValue (p : ℝ) (π : Policy) : ℝ :=
  sInf {r | ∃ σ, IsEquilibriumSelection G M p π σ ∧ expectedAggregateEffort p π σ = r}

/-- **Value of a policy for a pessimistic government maximizing safety.** The smallest expected
probability that a random individual is safe over equilibrium selections under the policy `π`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 3.2, Definition 3 with the
objective (9). -/
noncomputable def pessimisticSafetyValue (p : ℝ) (π : Policy) : ℝ :=
  sInf {r | ∃ σ, IsEquilibriumSelection G M p π σ ∧ expectedSafety G M p π σ = r}

variable {G M}

/-- **The government values reduce to the unilateral effort.** For `p ∈ [0, 1]`, the optimistic
and pessimistic aggregate-effort values of a policy are `α(G)` and `m(G)` times
`value p π e = 𝔼_{ι, ι_S}[e*]`, and, if `G` has a vertex and a profile tight at `1`, the pessimistic
safety value is `value p π (μ ↦ b̄_μ(e μ)) = 𝔼_{ι, ι_S}[b(e*_{ι_S}; ι)]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1 and Appendix A.3 (the
government objectives reduce to `e*(μ)` and `b(e*(μ))`). -/
theorem government_values {e : ℝ → ℝ} (he : M.IsUnilateralEffort e) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (π : Policy) :
    optimisticEffortValue G M p π = G.indepNum * value p π e ∧
      pessimisticEffortValue G M p π = minAggregateEffort G * value p π e ∧
      (Nonempty V → (∃ y, IsTight G 1 y) →
        pessimisticSafetyValue G M p π = value p π (fun μ => M.expectedBenefit μ (e μ))) := by
  obtain ⟨h1, -, h2, -, h3⟩ := equilibrium_objectives G M he hp π
  rw [expectedUnilateralEffort_eq hp] at h1 h2
  refine ⟨h1.csSup_eq, h2.csInf_eq, fun hV hy => ?_⟩
  rw [pessimisticSafetyValue, (h3 hV hy).csInf_eq, expectedUnilateralSafety_eq M hp]
  rfl

/-- **Full disclosure and no disclosure as optimal policies.** Let `e` be the unilateral effort
and `p ∈ [0, 1]`.

1. (Optimistic and pessimistic aggregate effort) If `𝓡(b; μ) > 0` for every belief `μ ∈ (0, 1)`,
   disclosing nothing is optimal: every uninformative policy has the largest value. If
   `𝓡(b; μ) < 0` for every belief, full disclosure is optimal.
2. (Pessimistic safety) If `G` has a vertex and a profile tight at `1` (as when a distributed
   equilibrium exists), the same holds for the pessimistic safety value with `𝓡̃(b; μ)` in place
   of `𝓡(b; μ)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 2, parts 1–3, and its proof
in Appendix A.3 (with the concavification argument of Kamenica and Gentzkow). -/
theorem optimal_disclosure {e : ℝ → ℝ} (he : M.IsUnilateralEffort e) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    ((∀ μ ∈ Ioo (0 : ℝ) 1, 0 < M.riskIndex e μ) → ∀ π π₀ : Policy, π₀.IsUninformative →
        optimisticEffortValue G M p π ≤ optimisticEffortValue G M p π₀ ∧
          pessimisticEffortValue G M p π ≤ pessimisticEffortValue G M p π₀) ∧
      ((∀ μ ∈ Ioo (0 : ℝ) 1, M.riskIndex e μ < 0) → ∀ π : Policy,
        optimisticEffortValue G M p π ≤ optimisticEffortValue G M p Policy.fullDisclosure ∧
          pessimisticEffortValue G M p π ≤ pessimisticEffortValue G M p Policy.fullDisclosure) ∧
      (Nonempty V → (∃ y, IsTight G 1 y) →
        ((∀ μ ∈ Ioo (0 : ℝ) 1, 0 < M.safetyRiskIndex e μ) → ∀ π π₀ : Policy,
            π₀.IsUninformative → pessimisticSafetyValue G M p π ≤ pessimisticSafetyValue G M p π₀) ∧
          ((∀ μ ∈ Ioo (0 : ℝ) 1, M.safetyRiskIndex e μ < 0) → ∀ π : Policy,
            pessimisticSafetyValue G M p π ≤
              pessimisticSafetyValue G M p Policy.fullDisclosure)) := by
  have hα : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  have hm : 0 ≤ minAggregateEffort G := minAggregateEffort_nonneg (G := G)
  have hcurv := he.strictConcaveOn_strictConvexOn (a := 0) (b := 1) subset_rfl
  have hcurvS := he.strictConcaveOn_strictConvexOn_safety (a := 0) (b := 1) subset_rfl
  refine ⟨fun hR π π₀ h₀ => ?_, fun hR π => ?_, fun hV hy => ⟨fun hR π π₀ h₀ => ?_, fun hR π => ?_⟩⟩
  · have hle := value_le_of_concaveOn (hcurv.1 hR).concaveOn hp π
    rw [← value_of_isUninformative h₀ e] at hle
    rw [(government_values (G := G) he hp π).1, (government_values (G := G) he hp π₀).1,
      (government_values (G := G) he hp π).2.1, (government_values (G := G) he hp π₀).2.1]
    exact ⟨mul_le_mul_of_nonneg_left hle hα, mul_le_mul_of_nonneg_left hle hm⟩
  · have hle := value_le_of_convexOn (hcurv.2 hR).convexOn hp π
    rw [(government_values (G := G) he hp π).1,
      (government_values (G := G) he hp Policy.fullDisclosure).1,
      (government_values (G := G) he hp π).2.1,
      (government_values (G := G) he hp Policy.fullDisclosure).2.1]
    exact ⟨mul_le_mul_of_nonneg_left hle hα, mul_le_mul_of_nonneg_left hle hm⟩
  · have hle := value_le_of_concaveOn (hcurvS.1 hR).concaveOn hp π
    rw [← value_of_isUninformative h₀ (fun μ => M.expectedBenefit μ (e μ))] at hle
    rw [(government_values (G := G) he hp π).2.2 hV hy,
      (government_values (G := G) he hp π₀).2.2 hV hy]
    exact hle
  · rw [(government_values (G := G) he hp π).2.2 hV hy,
      (government_values (G := G) he hp Policy.fullDisclosure).2.2 hV hy]
    exact value_le_of_convexOn (hcurvS.2 hR).convexOn hp π

/-- A single change of curvature gives an optimal exaggerating or downplaying policy for any
nonnegative multiple of the objective. -/
private lemma exists_optimal_of_curvature {O : ℝ → ℝ} (hO : ContinuousOn O (Icc 0 1)) {m p : ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    (ConvexOn ℝ (Icc 0 m) O → ConcaveOn ℝ (Icc m 1) O →
        ∃ π : Policy, π.IsExaggeration ∧ ∀ π' : Policy, ∀ a : ℝ, 0 ≤ a →
          a * value p π' O ≤ a * value p π O) ∧
      (ConcaveOn ℝ (Icc 0 m) O → ConvexOn ℝ (Icc m 1) O →
        ∃ π : Policy, π.IsDownplay ∧ ∀ π' : Policy, ∀ a : ℝ, 0 ≤ a →
          a * value p π' O ≤ a * value p π O) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨π, hπ, hmax⟩ := exists_isExaggeration_forall_value_le hO hm h1 h2 hp
    exact ⟨π, hπ, fun π' a ha => mul_le_mul_of_nonneg_left (hmax π') ha⟩
  · obtain ⟨π, hπ, hmax⟩ := exists_isDownplay_forall_value_le hO hm h1 h2 hp
    exact ⟨π, hπ, fun π' a ha => mul_le_mul_of_nonneg_left (hmax π') ha⟩

/-- **Exaggeration and downplay as optimal policies.** Let `e` be the unilateral effort,
`p ∈ [0, 1]` and `μₑ ∈ [0, 1]`.

1. (Optimistic and pessimistic aggregate effort) If `𝓡(b; μ) < 0` for `μ ∈ (0, μₑ)` and
   `𝓡(b; μ) > 0` for `μ ∈ (μₑ, 1)`, some exaggerating policy (the high level always announced) is
   optimal for both governments; if `𝓡(b; μ) > 0` for `μ ∈ (0, μₑ)` and `𝓡(b; μ) < 0` for
   `μ ∈ (μₑ, 1)`, some downplaying policy (the low level always announced) is optimal for both.
2. (Pessimistic safety) If `G` has a vertex and a profile tight at `1`, the same holds for the
   pessimistic safety value with `𝓡̃(b; μ)` in place of `𝓡(b; μ)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 3, parts 1–3, and its proof
in Appendix A.4 (exaggeration and downplay in the source's sense, the low (high) level announced as
high (low) "with some non-negative probability"). -/
theorem optimal_exaggeration_downplay {e : ℝ → ℝ} (he : M.IsUnilateralEffort e) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) {μₑ : ℝ} (hμₑ : μₑ ∈ Icc (0 : ℝ) 1) :
    ((∀ μ ∈ Ioo 0 μₑ, M.riskIndex e μ < 0) → (∀ μ ∈ Ioo μₑ 1, 0 < M.riskIndex e μ) →
        ∃ π : Policy, π.IsExaggeration ∧ ∀ π' : Policy,
          optimisticEffortValue G M p π' ≤ optimisticEffortValue G M p π ∧
            pessimisticEffortValue G M p π' ≤ pessimisticEffortValue G M p π) ∧
      ((∀ μ ∈ Ioo 0 μₑ, 0 < M.riskIndex e μ) → (∀ μ ∈ Ioo μₑ 1, M.riskIndex e μ < 0) →
        ∃ π : Policy, π.IsDownplay ∧ ∀ π' : Policy,
          optimisticEffortValue G M p π' ≤ optimisticEffortValue G M p π ∧
            pessimisticEffortValue G M p π' ≤ pessimisticEffortValue G M p π) ∧
      (Nonempty V → (∃ y, IsTight G 1 y) →
        ((∀ μ ∈ Ioo 0 μₑ, M.safetyRiskIndex e μ < 0) →
            (∀ μ ∈ Ioo μₑ 1, 0 < M.safetyRiskIndex e μ) →
            ∃ π : Policy, π.IsExaggeration ∧ ∀ π' : Policy,
              pessimisticSafetyValue G M p π' ≤ pessimisticSafetyValue G M p π) ∧
          ((∀ μ ∈ Ioo 0 μₑ, 0 < M.safetyRiskIndex e μ) →
            (∀ μ ∈ Ioo μₑ 1, M.safetyRiskIndex e μ < 0) →
            ∃ π : Policy, π.IsDownplay ∧ ∀ π' : Policy,
              pessimisticSafetyValue G M p π' ≤ pessimisticSafetyValue G M p π)) := by
  have hα : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  have hm : 0 ≤ minAggregateEffort G := minAggregateEffort_nonneg (G := G)
  have hL : Icc 0 μₑ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hμₑ.2
  have hU : Icc μₑ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hμₑ.1
  have hE := exists_optimal_of_curvature he.continuousOn hμₑ hp
  have hS := exists_optimal_of_curvature he.continuousOn_safety hμₑ hp
  have hval : ∀ π, optimisticEffortValue G M p π = G.indepNum * value p π e ∧
      pessimisticEffortValue G M p π = minAggregateEffort G * value p π e :=
    fun π => ⟨(government_values (G := G) he hp π).1, (government_values (G := G) he hp π).2.1⟩
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun hV hy => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · obtain ⟨π, hπ, hmax⟩ := hE.1 ((he.strictConcaveOn_strictConvexOn hL).2 h1).convexOn
      ((he.strictConcaveOn_strictConvexOn hU).1 h2).concaveOn
    exact ⟨π, hπ, fun π' => by
      rw [(hval π').1, (hval π).1, (hval π').2, (hval π).2]
      exact ⟨hmax π' _ hα, hmax π' _ hm⟩⟩
  · obtain ⟨π, hπ, hmax⟩ := hE.2 ((he.strictConcaveOn_strictConvexOn hL).1 h1).concaveOn
      ((he.strictConcaveOn_strictConvexOn hU).2 h2).convexOn
    exact ⟨π, hπ, fun π' => by
      rw [(hval π').1, (hval π).1, (hval π').2, (hval π).2]
      exact ⟨hmax π' _ hα, hmax π' _ hm⟩⟩
  · obtain ⟨π, hπ, hmax⟩ := hS.1 ((he.strictConcaveOn_strictConvexOn_safety hL).2 h1).convexOn
      ((he.strictConcaveOn_strictConvexOn_safety hU).1 h2).concaveOn
    refine ⟨π, hπ, fun π' => ?_⟩
    rw [(government_values (G := G) he hp π').2.2 hV hy,
      (government_values (G := G) he hp π).2.2 hV hy]
    simpa using hmax π' 1 zero_le_one
  · obtain ⟨π, hπ, hmax⟩ := hS.2 ((he.strictConcaveOn_strictConvexOn_safety hL).1 h1).concaveOn
      ((he.strictConcaveOn_strictConvexOn_safety hU).2 h2).convexOn
    refine ⟨π, hπ, fun π' => ?_⟩
    rw [(government_values (G := G) he hp π').2.2 hV hy,
      (government_values (G := G) he hp π).2.2 hV hy]
    simpa using hmax π' 1 zero_le_one

end Government

end Domains.Biology.Epidemiology.NetworkedInformationDisclosure
