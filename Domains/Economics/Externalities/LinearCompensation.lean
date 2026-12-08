/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DiscountedRepeatedGame
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The linear compensation strategy in repeated public good games

Heitzig, Lessmann and Zou model international climate agreements as a repeated public good
game. In every period each player chooses a real contribution (in the emissions game, the
reduction of its net emissions below a reference scenario), the benefits depend on the total
contribution, and each player's cost depends on its own and the total contribution. The players
have agreed on individual targets. Under the strategy of linear compensation (LinC) each player
contributes its current liability: the liabilities start at the targets, and after each period
a player's liability is its target plus a compensation factor `α` times the difference between
its own shortfall and the mean shortfall of that period.

## Main definitions

* `RepeatedPublicGoodGame`: the game, with benefit functions, a total cost function, individual
  costs, a cost sensitivity, a discount factor and individual targets.
* `shortfall` and `meanShortfall`: the shortfalls of the contributions from the liabilities.
* `RepeatedPublicGoodGame.liability`: the liabilities after a public history.
* `RepeatedPublicGoodGame.IsLinC`: a player applies linear compensation.
* `RepeatedPublicGoodGame.groupMarginalBenefit` and
  `RepeatedPublicGoodGame.costSensitivityAtTarget`: the quantities `β_G` and `γ⋆` of the source.

## Implementation notes

Contribution profiles, public histories and strategy profiles are the library's
`DiscountedRepeatedGame.Joint`, `DiscountedRepeatedGame.History` and
`DiscountedRepeatedGame.Policy` for real actions: a history lists the contribution profiles of
the periods played so far, newest first, and the empty history is the start of the first period.

The cost-sensitivity conditions are required for all real contributions, as in the source. With
at least one player they force the cost sensitivity to vanish everywhere and every cost to be at
most `0` (see #27764); the tests check this.

## References

* J. Heitzig, K. Lessmann and Y. Zou, *Self-enforcing strategies to deter free-riding in the
  climate change mitigation game and other repeated public good games*, Proc. Natl. Acad. Sci.
  USA 108(38) (2011), 15739–15744, https://doi.org/10.1073/pnas.1106265108.
-/

@[expose] public section

namespace Domains.Economics.LinearCompensation

open MathlibExt.GameTheory.DiscountedRepeatedGame

variable {ι : Type*} [Fintype ι]

/-- **Repeated public good game of Heitzig, Lessmann and Zou.** Finitely many players play
infinitely many periods. In each period every player chooses a real contribution, and the
contributions become public after the period. When player `i` contributes `q` and the total
contribution is `Q`, its benefit is `f i Q` and its cost is `c i q Q`. The benefit functions
`f i` and the total cost function `g` are twice differentiable, `f i 0 = g 0 = 0`, `f i' > 0`,
`f i'' ≤ 0`, `g' > 0` and `g'' > 0`. The cost sensitivity `γ` bounds how costs respond to
contributions: for every player, contribution `q`, total contribution `Q` and `x > 0`, lowering
both `q` and `Q` by `x` lowers the player's cost by at most `x * γ Q`, raising `q` by `x` with `Q`
fixed raises it by at least `x * γ Q`, and the cost is `0` when `Q ≤ 0`. The players discount
future payoffs with a common factor `δ` with `0 < δ < 1`, and they have agreed on individual
targets `qStar i` whose total is the target total contribution `QStar`.

Source: introduced here, for the repeated public good game of Heitzig, Lessmann and Zou
(J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the
climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci. USA
108 (2011) 15739–15744 (the version read: the published version on PubMed Central, PMC3179122),
"Framework", "The Public Good Game", with its first footnote, and Table 1), which is stated
there with `g ≥ 0`, `g' ≥ 0` and `g'' ≥ 0`, with `δ > 0` a lower bound on the players'
discounting (each prefers one payoff unit in period `t + 1` to `δ` payoff units in period `t`),
with the total cost `g Q` shared among the players, with `QStar` the total contribution that
maximizes the total payoff, and with targets that give no group of players an incentive to
contribute more than its joint target. -/
structure RepeatedPublicGoodGame (ι : Type*) [Fintype ι] where
  /-- Player `i`'s benefit as a function of the total contribution. -/
  f : ι → ℝ → ℝ
  /-- The total cost as a function of the total contribution. -/
  g : ℝ → ℝ
  /-- Player `i`'s cost as a function of its own contribution and the total contribution. -/
  c : ι → ℝ → ℝ → ℝ
  /-- The cost sensitivity, a function of the total contribution. -/
  γ : ℝ → ℝ
  /-- The common discount factor. -/
  δ : ℝ
  /-- The individual targets. -/
  qStar : ι → ℝ
  /-- The target total contribution. -/
  QStar : ℝ
  /-- The benefit functions are differentiable. -/
  differentiable_f : ∀ i, Differentiable ℝ (f i)
  /-- The derivatives of the benefit functions are differentiable. -/
  differentiable_deriv_f : ∀ i, Differentiable ℝ (deriv (f i))
  /-- The total cost function is differentiable. -/
  differentiable_g : Differentiable ℝ g
  /-- The derivative of the total cost function is differentiable. -/
  differentiable_deriv_g : Differentiable ℝ (deriv g)
  /-- Benefits vanish at total contribution `0`. -/
  f_zero : ∀ i, f i 0 = 0
  /-- The total cost vanishes at total contribution `0`. -/
  g_zero : g 0 = 0
  /-- Marginal benefits are positive. -/
  deriv_f_pos : ∀ i Q, 0 < deriv (f i) Q
  /-- Marginal benefits are nonincreasing: `f i'' ≤ 0`. -/
  deriv_deriv_f_nonpos : ∀ i Q, deriv (deriv (f i)) Q ≤ 0
  /-- Marginal total costs are positive. -/
  deriv_g_pos : ∀ Q, 0 < deriv g Q
  /-- Marginal total costs are increasing: `g'' > 0`. -/
  deriv_deriv_g_pos : ∀ Q, 0 < deriv (deriv g) Q
  /-- Lowering a player's contribution and the total contribution by `x > 0` lowers its cost by
  at most `x * γ Q`. -/
  cost_sub_cost_sub_le : ∀ i q Q x, 0 < x → c i q Q - c i (q - x) (Q - x) ≤ x * γ Q
  /-- Raising a player's contribution by `x > 0` with the total contribution fixed raises its
  cost by at least `x * γ Q`. -/
  le_cost_add_sub_cost : ∀ i q Q x, 0 < x → x * γ Q ≤ c i (q + x) Q - c i q Q
  /-- Costs vanish when the total contribution is at most `0`. -/
  cost_eq_zero_of_nonpos : ∀ i q Q, Q ≤ 0 → c i q Q = 0
  /-- The discount factor is positive. -/
  δ_pos : 0 < δ
  /-- The discount factor is less than `1`. -/
  δ_lt_one : δ < 1
  /-- The individual targets add up to the target total contribution. -/
  sum_qStar : ∑ i, qStar i = QStar

/-- **Shortfall.** When the liabilities are `ℓ` and the contributions `q`, the shortfall of
player `i` is `max (ℓ i - q i) 0`: the amount by which its contribution falls short of its
liability, and `0` when it contributes at least its liability, so that contributions above the
liability are not counted.

Source: J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in
the climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci.
USA 108 (2011) 15739–15744 (the version read: the published version on PubMed Central,
PMC3179122), "Results", "The Strategy of Linear Compensation (LinC)", and Table 1. -/
def shortfall (ℓ q : ι → ℝ) (i : ι) : ℝ :=
  max (ℓ i - q i) 0

/-- **Mean shortfall.** When the liabilities are `ℓ` and the contributions `q`, the mean
shortfall is the sum of the players' shortfalls divided by the number of players. With no
players it is read as `0`.

Source: J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in
the climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci.
USA 108 (2011) 15739–15744 (the version read: the published version on PubMed Central,
PMC3179122), "Results", "The Strategy of Linear Compensation (LinC)", and Table 1. -/
noncomputable def meanShortfall (ℓ q : ι → ℝ) : ℝ :=
  (∑ j, shortfall ℓ q j) / Fintype.card ι

namespace RepeatedPublicGoodGame

variable (P : RepeatedPublicGoodGame ι)

/-- **Liabilities of linear compensation.** For a compensation factor `α`, the liabilities
after a public history of contribution profiles, newest first. At the start of the first period
every player's liability is its target. After a period in which the liabilities were `ℓ` and the
contributions `q`, a player's liability is its target plus `α` times the difference between its
shortfall and the mean shortfall, `q⋆ᵢ + α (dᵢ - d̄)`. The recursion is written for every real
`α`.

Source: introduced here, for the liabilities of Heitzig, Lessmann and Zou (J. Heitzig,
K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change
mitigation game and other repeated public good games", Proc. Natl. Acad. Sci. USA 108 (2011)
15739–15744 (the version read: the published version on PubMed Central, PMC3179122),
"Results", "The Strategy of Linear Compensation (LinC)", Eq. 4), which are stated there for a
positive compensation factor `α`. -/
noncomputable def liability (α : ℝ) : History (fun _ : ι => ℝ) → ι → ℝ
  | [] => P.qStar
  | q :: h => fun i =>
    P.qStar i + α * (shortfall (liability α h) q i - meanShortfall (liability α h) q)

/-- **Linear compensation (LinC).** Under the strategy profile `σ`, player `i` applies linear
compensation with the compensation factor `α` if `α > 0` and, after every public history, the
player contributes its current liability.

Source: introduced here, for every compensation factor `α > 0`, for the strategy of linear
compensation of Heitzig, Lessmann and Zou (J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing
strategies to deter free-riding in the climate change mitigation game and other repeated public
good games", Proc. Natl. Acad. Sci. USA 108 (2011) 15739–15744 (the version read: the published
version on PubMed Central, PMC3179122), "Results", "The Strategy of Linear Compensation (LinC)",
Eqs. 4 and 5), which is stated there for a compensation factor that satisfies its bound [5]. -/
def IsLinC (α : ℝ) (σ : Policy (fun _ : ι => ℝ)) (i : ι) : Prop :=
  0 < α ∧ ∀ h, σ h i = P.liability α h i

/-- **Marginal benefit of a group at the target.** For a group `G` of players, `β_G` is the sum
over `i ∈ G` of the derivatives of the benefit functions `f i` at the target total contribution
`QStar`.

Source: J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in
the climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci.
USA 108 (2011) 15739–15744 (the version read: the published version on PubMed Central,
PMC3179122), "Results", "Deterring Simple Free-Riding by Groups of Players", and Table 1. -/
noncomputable abbrev groupMarginalBenefit (G : Finset ι) : ℝ :=
  ∑ i ∈ G, deriv (P.f i) P.QStar

/-- **Cost sensitivity at the target.** `γ⋆` is the cost sensitivity `γ` at the target total
contribution `QStar`.

Source: J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in
the climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci.
USA 108 (2011) 15739–15744 (the version read: the published version on PubMed Central,
PMC3179122), "Results", "Deterring Simple Free-Riding by Groups of Players", and Table 1. -/
abbrev costSensitivityAtTarget : ℝ :=
  P.γ P.QStar

end RepeatedPublicGoodGame

-- After every history, the liabilities sum to the target total contribution: the page's
-- "liabilities always sum to Q⋆".
theorem RepeatedPublicGoodGame.sum_liability (P : RepeatedPublicGoodGame ι) (α : ℝ) :
    ∀ h, ∑ i, P.liability α h i = P.QStar
  | [] => P.sum_qStar
  | q :: h => by
    simp only [RepeatedPublicGoodGame.liability]
    rw [Finset.sum_add_distrib, P.sum_qStar, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hn | hn
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hn)
      simp [Finset.univ_eq_empty]
    · rw [meanShortfall, mul_div_cancel₀ _ hn, sub_self, mul_zero, add_zero]

-- If every player applies linear compensation, the liabilities are the targets after every
-- period: nobody falls short.
private theorem liability_cons_of_isLinC (P : RepeatedPublicGoodGame ι) {α : ℝ}
    {σ : Policy (fun _ : ι => ℝ)} (hσ : ∀ i, P.IsLinC α σ i) (h : History (fun _ : ι => ℝ)) :
    P.liability α (σ h :: h) = P.qStar := by
  have hq : σ h = P.liability α h := funext fun i => (hσ i).2 h
  have hd : ∀ i, shortfall (P.liability α h) (σ h) i = 0 := fun i => by
    simp [shortfall, hq]
  funext i
  simp only [RepeatedPublicGoodGame.liability, hd, meanShortfall, Finset.sum_const_zero, zero_div,
    sub_zero, mul_zero, add_zero]

private theorem liability_historyAt (P : RepeatedPublicGoodGame ι) {α : ℝ}
    {σ : Policy (fun _ : ι => ℝ)} (hσ : ∀ i, P.IsLinC α σ i) :
    ∀ (n : ℕ) (h : History (fun _ : ι => ℝ)), P.liability α h = P.qStar →
      P.liability α (historyAt σ h n) = P.qStar
  | 0, _, hh => hh
  | n + 1, h, _ => liability_historyAt P hσ n (σ h :: h) (liability_cons_of_isLinC P hσ h)

-- When every player applies linear compensation, every player contributes its target in every
-- period of the play from the start: the page's "the targets are played forever".
theorem RepeatedPublicGoodGame.play_eq_qStar_of_isLinC (P : RepeatedPublicGoodGame ι) {α : ℝ}
    {σ : Policy (fun _ : ι => ℝ)} (hσ : ∀ i, P.IsLinC α σ i) (t : ℕ) :
    σ (historyAt σ [] t) = P.qStar := by
  funext i
  rw [(hσ i).2, liability_historyAt P hσ t [] rfl]

end Domains.Economics.LinearCompensation
