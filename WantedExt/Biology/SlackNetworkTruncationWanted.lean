/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of slack-network truncations of the chemical master equation

A stochastic reaction network on `ℕ^S` can be truncated to the states with `w ⬝ᵥ x ≤ N` by
adding a *slack reactant* `Y`, conserved together with the species as `w ⬝ᵥ X + Y = N`, whose
coefficient in a complex `c` is `u - w ⬝ᵥ c`. The slack reactant is eliminated through the
conservation law: the slack chain `X_N` has the jumps of the original chain `X` and the
propensities `λ_r(x) 1{u - w ⬝ᵥ src_r ≤ N - w ⬝ᵥ x}`, so that a reaction is switched off exactly
when it would need more slack than is left. Kim, Dark, Enciso and Sindi show that, as `N → ∞`,
the transition probabilities of `X_N` converge to those of `X`, its stationary distributions
converge in `ℓ¹` under a mixing bound uniform in `N`, and so do the first passage times and
their means; a Foster–Lyapunov function gives the hypotheses of the last result.

Increasing `N` only switches reactions on, so the state spaces `S_N` of the slack chains
increase with `N`. When every weight `w s` is positive, `S_N` lies in the finite set
`{x : w ⬝ᵥ x ≤ N}` (the slack coefficients being nonnegative), so the slack chains do not
explode. The source states its Lyapunov criterion (Theorem 5.4) without requiring the sublevel
sets of `V` to be finite, which the Foster–Lyapunov criterion of Meyn and Tweedie applied in its
proof needs; the statement below adds that requirement. Without it the criterion fails: for the
walk `∅ → A` at rate `2` and `A → ∅` at rate `1` (when `A ≥ 1`), the constant `V = 1` with
`C = D = 1` satisfies the other conditions, but the chain is transient and has no stationary
distribution.

## Main definitions

- `slackCRN M w u N`: the slack network of `M` for the bound `w ⬝ᵥ x ≤ N`.
- `transitionProb M x y t`: the probability that the chain started at `x` is at `y` at time `t`.
- `stateSpace M x₀`, `IsIrreducibleFrom M x₀`, `IsNonExplosiveFrom M x₀`.
- `IsStationaryOn M x₀ π`: `π` is a stationary distribution of the chain on `stateSpace M x₀`.
- `firstPassage`, `survivalProb`, `meanFirstPassage`: the first passage time to a set `K`, the
  probability `P(τ > t)` and the mean `E τ`.

## Main statement

- `convergence_of_slack_network_truncations` (wanted).

## References

- J. Kim, J. Dark, G. Enciso and S. Sindi, "Slack reactants: A state-space truncation framework
  to estimate quantitative behavior of the chemical master equation", *The Journal of Chemical
  Physics* 153 (2020), 054117, <https://doi.org/10.1063/5.0013457>; preprint arXiv:2005.05503,
  Section 3.2 and Theorems 5.1–5.4.
- S. P. Meyn and R. L. Tweedie, "Stability of Markovian processes III: Foster–Lyapunov criteria
  for continuous-time processes", *Advances in Applied Probability* 25 (1993), 518–548.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal Matrix

namespace WantedExt.Biology.SlackNetworkTruncationWanted

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)

variable {S ρ : Type*}

/-- The **slack network** of the stochastic reaction network `M` for the conservation bound
`w ⬝ᵥ x ≤ N`, with slack coefficient `u - w ⬝ᵥ c` in each complex `c`, written on the original
species: the slack count `y = N - w ⬝ᵥ x` is eliminated through the conservation law
`w ⬝ᵥ x + y = N`. It has the reactions of `M`, and reaction `r` has the propensity
`λ_r(x) 1{y ≥ u - w ⬝ᵥ src_r}` (comparison in `ℤ`), where `λ_r` is the propensity of `r` in `M`:
it is switched off exactly at the states that lack the slack it consumes. -/
noncomputable def slackCRN [Fintype S] (M : StochasticCRN S ρ) (w : S → ℕ) (u N : ℕ) :
    StochasticCRN S ρ where
  network := M.network
  propensity r x :=
    if ((u : ℤ) - (w ⬝ᵥ M.network.src r : ℕ)) ≤ (N : ℤ) - (w ⬝ᵥ x : ℕ) then M.propensity r x
    else 0
  propensity_nonneg r x := by
    split_ifs
    · exact M.propensity_nonneg r x
    · exact le_rfl
  propensity_eq_zero r x h := by
    split_ifs
    · exact M.propensity_eq_zero r x h
    · rfl

/-- `y` is one step from `x` in the chain `M`: some reaction `r` has positive propensity at `x`
and leads from `x` to `y = x - src_r + prod_r`. -/
def Step (M : StochasticCRN S ρ) (x y : S → ℕ) : Prop :=
  ∃ r, 0 < M.propensity r x ∧ M.jump r x = y

/-- The **state space** of the chain `M` started at `x₀`: the states reached from `x₀` in finitely
many steps (`Step`), `x₀` included. -/
def stateSpace (M : StochasticCRN S ρ) (x₀ : S → ℕ) : Set (S → ℕ) :=
  {x | Relation.ReflTransGen (Step M) x₀ x}

/-- The chain `M` started at `x₀` is **irreducible**: every state of its state space leads back
to `x₀` in finitely many steps, so the state space is a single communicating class. -/
def IsIrreducibleFrom (M : StochasticCRN S ρ) (x₀ : S → ℕ) : Prop :=
  ∀ x ∈ stateSpace M x₀, Relation.ReflTransGen (Step M) x x₀

/-- The chain `M` started at `x₀` is **non-explosive**: almost surely under the input law its
jump times tend to `∞`, so its path is defined at every time. -/
def IsNonExplosiveFrom [Finite S] [Fintype ρ] (M : StochasticCRN S ρ) (x₀ : S → ℕ) : Prop :=
  ∀ᵐ ω ∂M.inputMeasure, Tendsto (M.jumpTime x₀ ω) atTop atTop

/-- The **transition probability** `P_x(X_t = y)` of the chain `M`: the probability under the
input law that the path started at `x` is at `y` at time `t`. As a function of `y` it is the
solution `p(y, t)` of the chemical master equation started at `x`. -/
noncomputable def transitionProb [Finite S] [Fintype ρ] (M : StochasticCRN S ρ) (x y : S → ℕ)
    (t : ℝ) : ℝ :=
  M.inputMeasure.real {ω | M.path x ω t = y}

/-- `π` is a **stationary distribution** of the chain `M` on the state space of `x₀`: a
probability vector on `ℕ^S` that vanishes off `stateSpace M x₀` and is invariant,
`∑ x, π x P_x(X_t = y) = π y` for every state `y` and every time `t ≥ 0`. -/
def IsStationaryOn [Finite S] [Fintype ρ] (M : StochasticCRN S ρ) (x₀ : S → ℕ)
    (π : (S → ℕ) → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ HasSum π 1 ∧ (∀ x ∉ stateSpace M x₀, π x = 0) ∧
    ∀ y (t : ℝ), 0 ≤ t → HasSum (fun x => π x * transitionProb M x y t) (π y)

/-- The **first passage time** `τ = inf {t ≥ 0 : X_t ∈ K}` of the path of `M` started at `x₀`
to the set `K`, in `[0, ∞]`; it is `∞` when the path never enters `K`. -/
noncomputable def firstPassage [Fintype ρ] (M : StochasticCRN S ρ) (x₀ : S → ℕ)
    (K : Set (S → ℕ)) (ω : ℕ → ((S → ℕ) → (S → ℕ)) × ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t ∧ M.path x₀ ω t ∈ K), ENNReal.ofReal t

/-- The **survival probability** `P(τ > t)` of the first passage time of `M` from `x₀` to `K`. -/
noncomputable def survivalProb [Finite S] [Fintype ρ] (M : StochasticCRN S ρ) (x₀ : S → ℕ)
    (K : Set (S → ℕ)) (t : ℝ) : ℝ :=
  M.inputMeasure.real {ω | ENNReal.ofReal t < firstPassage M x₀ K ω}

/-- The **mean first passage time** `E τ ∈ [0, ∞]` of `M` from `x₀` to `K`. -/
noncomputable def meanFirstPassage [Finite S] [Fintype ρ] (M : StochasticCRN S ρ) (x₀ : S → ℕ)
    (K : Set (S → ℕ)) : ℝ≥0∞ :=
  ∫⁻ ω, firstPassage M x₀ K ω ∂M.inputMeasure

/-- **Convergence of slack-network truncations of the chemical master equation.** Let `M` be a
stochastic reaction network on finitely many species `S` with finitely many reactions, and let
`X` be its chain started at `x₀`. Fix conservation weights `w : S → ℕ` and an integer `u > 0`
with `w ⬝ᵥ src_r ≤ u` and `w ⬝ᵥ prod_r ≤ u` for every reaction `r`, so that the slack coefficient
`u - w ⬝ᵥ c` of every complex `c` of the network is nonnegative. For `N > w ⬝ᵥ x₀` let `X_N` be
the chain of the slack network `slackCRN M w u N` started at `x₀`, with state space
`S_N = stateSpace (slackCRN M w u N) x₀`, and let `S = stateSpace M x₀`. Write
`p(x, t) = P(X_t = x)` and `p_N(x, t) = P(X_N(t) = x)` (`transitionProb`), `‖f‖₁ = ∑ x, |f x|`
over `ℕ^S`, and call `π` a stationary distribution of `X` (of `X_N`) when `IsStationaryOn` holds
for `M` (for `slackCRN M w u N`) and `x₀`. Assume that `X` and every `X_N` are non-explosive and
irreducible. Then:

1. for every state `x` and time `t ≥ 0`, `|p(x, t) - p_N(x, t)| → 0` as `N → ∞`;
2. if `π` is a stationary distribution of `X`, each `π_N` (`N > w ⬝ᵥ x₀`) is a stationary
   distribution of `X_N`, and `h : ℝ → ℝ` with `h(t) → 0` as `t → ∞` satisfies
   `‖p_N(·, t) - π_N‖₁ ≤ h(t)` for all `N > w ⬝ᵥ x₀` and `t ≥ 0`, then `‖π - π_N‖₁ → 0`;
3. let `K ⊆ ℕ^S`, let `τ` be the first passage time of `X` to `K` and `τ_N` that of `X_N` to
   `K ∩ S_N` (`firstPassage`). If `π` is a stationary distribution of `X`, each `π_N`
   (`N > w ⬝ᵥ x₀`) is a stationary distribution of `X_N`, and `‖π - π_N‖₁ → 0`, then
   `|P(τ > t) - P(τ_N > t)| → 0` for every `t ≥ 0`. If moreover `E τ < ∞` and some `g`,
   integrable on `(0, ∞)`, has `P(τ_N > t) ≤ g(t)` for all `N > w ⬝ᵥ x₀` and `t ≥ 0`, then
   `E τ_N → E τ` in `[0, ∞]`;
4. the hypotheses of item 3 hold for every `K` that meets `S`, with stationary distributions
   `π` of `X` and `π_N` of `X_N` for `N > w ⬝ᵥ x₀`, if some `V : ℕ^S → ℝ` and constants
   `C, D > 0` satisfy: `V ≥ 1` on `S`; `{x ∈ S : V x ≤ m}` is finite for every `m`; `V y ≤ V x`
   whenever `N > w ⬝ᵥ x₀`, `x ∈ S_{N+1} \ S_N` and `y ∈ S_N`; and the drift bound
   `∑_r λ_r(x) (V(x - src_r + prod_r) - V(x)) ≤ -C V(x) + D` (`M.generator`) at every `x ∈ ℕ^S`.

Here the slack chain is written on the original species, its slack count `N - w ⬝ᵥ x` being
determined by the conservation law, as in the source. The non-explosion of `X` is the source's
standing assumption that the network is well defined for all times; the non-explosion of the
`X_N` and the nonnegativity of the slack coefficients are implicit in the source's
construction.

Source: J. Kim, J. Dark, G. Enciso and S. Sindi, "Slack reactants: A state-space truncation
framework to estimate quantitative behavior of the chemical master equation", J. Chem. Phys.
153 (2020), 054117; arXiv:2005.05503, Section 3.2 (the slack network and its intensities) and
Theorems 5.1–5.4. The source's Theorem 5.4 does not require the sublevel sets of `V` to be
finite; the Foster–Lyapunov criterion of S. P. Meyn and R. L. Tweedie (Adv. Appl. Probab. 25
(1993), 518–548) that its proof applies does. -/
theorem_wanted convergence_of_slack_network_truncations [Fintype S] [Fintype ρ]
    (M : StochasticCRN S ρ) (w : S → ℕ) (u : ℕ) (_hu : 0 < u)
    (_hD : ∀ r, w ⬝ᵥ M.network.src r ≤ u ∧ w ⬝ᵥ M.network.prod r ≤ u) (x₀ : S → ℕ)
    (_hX : IsNonExplosiveFrom M x₀) (_hXirr : IsIrreducibleFrom M x₀)
    (_hXN : ∀ N : ℕ, w ⬝ᵥ x₀ < N → IsNonExplosiveFrom (slackCRN M w u N) x₀)
    (_hXNirr : ∀ N : ℕ, w ⬝ᵥ x₀ < N → IsIrreducibleFrom (slackCRN M w u N) x₀) :
    (∀ (x : S → ℕ) (t : ℝ), 0 ≤ t →
      Tendsto (fun N : ℕ =>
        |transitionProb M x₀ x t - transitionProb (slackCRN M w u N) x₀ x t|) atTop (𝓝 0)) ∧
    (∀ (π : (S → ℕ) → ℝ) (πN : ℕ → (S → ℕ) → ℝ) (h : ℝ → ℝ), IsStationaryOn M x₀ π →
      (∀ N : ℕ, w ⬝ᵥ x₀ < N → IsStationaryOn (slackCRN M w u N) x₀ (πN N)) →
      Tendsto h atTop (𝓝 0) →
      (∀ N : ℕ, w ⬝ᵥ x₀ < N → ∀ t : ℝ, 0 ≤ t →
        ∑' x, |transitionProb (slackCRN M w u N) x₀ x t - πN N x| ≤ h t) →
      Tendsto (fun N : ℕ => ∑' x, |π x - πN N x|) atTop (𝓝 0)) ∧
    (∀ (K : Set (S → ℕ)) (π : (S → ℕ) → ℝ) (πN : ℕ → (S → ℕ) → ℝ), IsStationaryOn M x₀ π →
      (∀ N : ℕ, w ⬝ᵥ x₀ < N → IsStationaryOn (slackCRN M w u N) x₀ (πN N)) →
      Tendsto (fun N : ℕ => ∑' x, |π x - πN N x|) atTop (𝓝 0) →
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun N : ℕ => |survivalProb M x₀ K t -
          survivalProb (slackCRN M w u N) x₀ (K ∩ stateSpace (slackCRN M w u N) x₀) t|)
        atTop (𝓝 0)) ∧
      (meanFirstPassage M x₀ K < ∞ → ∀ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) →
        (∀ N : ℕ, w ⬝ᵥ x₀ < N → ∀ t : ℝ, 0 ≤ t →
          survivalProb (slackCRN M w u N) x₀ (K ∩ stateSpace (slackCRN M w u N) x₀) t ≤
            g t) →
        Tendsto (fun N : ℕ =>
            meanFirstPassage (slackCRN M w u N) x₀ (K ∩ stateSpace (slackCRN M w u N) x₀))
          atTop (𝓝 (meanFirstPassage M x₀ K)))) ∧
    (∀ (V : (S → ℕ) → ℝ) (C D : ℝ), 0 < C → 0 < D → (∀ x ∈ stateSpace M x₀, 1 ≤ V x) →
      (∀ m : ℝ, {x | x ∈ stateSpace M x₀ ∧ V x ≤ m}.Finite) →
      (∀ N : ℕ, w ⬝ᵥ x₀ < N → ∀ x y, x ∈ stateSpace (slackCRN M w u (N + 1)) x₀ →
        x ∉ stateSpace (slackCRN M w u N) x₀ → y ∈ stateSpace (slackCRN M w u N) x₀ →
        V y ≤ V x) →
      (∀ x, M.generator V x ≤ -C * V x + D) →
      ∃ (π : (S → ℕ) → ℝ) (πN : ℕ → (S → ℕ) → ℝ), IsStationaryOn M x₀ π ∧
        (∀ N : ℕ, w ⬝ᵥ x₀ < N → IsStationaryOn (slackCRN M w u N) x₀ (πN N)) ∧
        Tendsto (fun N : ℕ => ∑' x, |π x - πN N x|) atTop (𝓝 0) ∧
        ∀ K : Set (S → ℕ), (K ∩ stateSpace M x₀).Nonempty →
          meanFirstPassage M x₀ K < ∞ ∧
          ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) ∧ ∀ N : ℕ, w ⬝ᵥ x₀ < N → ∀ t : ℝ, 0 ≤ t →
            survivalProb (slackCRN M w u N) x₀ (K ∩ stateSpace (slackCRN M w u N) x₀) t ≤
              g t)

end WantedExt.Biology.SlackNetworkTruncationWanted
