/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# The Horn–Maggi–Staiger model of trade agreements with contracting costs

Horn, Maggi and Staiger's model of a trade agreement between Home and Foreign that is costly to
write, in one sector where Home imports a good, with:

* `Economy`: technologies, supplies and profits, utilities and demands, Home's demand being shifted
  by a parameter `α`, and the world price that clears the market under Home's tariff `τ` and
  production subsidy `s`;
* `Economy.homeWelfare` and `Economy.globalWelfare`: Home's welfare `W`, with a consumption and a
  production externality, and global welfare `W^g = W + W*`;
* `Economy.IsNoncooperative`: the noncooperative policies, maximizing `W`;
* `Model`: the concavity of `W` and `W^g`, the distribution of the state `(σ, γ, α)` and the costs
  of contracting;
* `Agreement` and `Agreement.cost`: the agreements that constrain the tariff and the subsidy by
  separate equalities in the state variables, and their cost `c_s n_s + c_p n_p`;
* `Model.IsHomeChoice` and `Model.IsOptimalAgreement`: Home's choice once the state is realized,
  and the agreements that maximize expected global welfare net of contracting costs.

## Implementation notes

The sector is the one in which Home imports, the source's other sector being its mirror image.
Prices are real numbers, and the supplies, profits and demands are those of profit-maximizing
producers and utility-maximizing consumers at positive prices; consumption levels are real
numbers. The world price is given for every policy pair, and a policy pair is nonprohibitive when
Home's imports are positive. A state is a triple `(σ, γ, α)`, the production externality, the
consumption externality and the demand shifter, and its distribution is any probability measure
on `ℝ × ℝ × ℝ`.

## References

* H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts",
  American Economic Review 100 (2010), 394–419.
-/

@[expose] public section

namespace Domains.Economics.HornMaggiStaiger

open MeasureTheory Set

/-- **The Horn–Maggi–Staiger economy.** Home and Foreign trade a good against a freely traded
numeraire, wages being $1$; Home's imports of the good, defined below, need not be positive (`Model`
assumes that Home is almost surely a natural importer). Home produces it from labor with a
technology $f$, concave on labor inputs $L \ge 0$; its supply $X(q)$ and profit $\Pi(q)$ at a
producer price $q > 0$ are the output and the profit $q f(L) - L$ of a profit-maximizing labor input
$L \ge 0$, and both are nondecreasing in $q$. Foreign likewise has a technology $f^*$, concave on
labor inputs $L \ge 0$, a supply $X^*$ and a profit $\Pi^*$. Home's consumers have a concave utility
$u(c; \alpha)$ from consuming $c$ units of the good, given a demand shifter $\alpha$, and their
demand $d(p; \alpha)$ at a consumer price $p > 0$ maximizes $u(c; \alpha) - p c$ over all real $c$
and is nonincreasing in $p$; Foreign's consumers likewise have a concave utility $u^*$ and a
nonincreasing demand $d^*$. Under Home's specific import tariff $\tau$ and specific production
subsidy $s$, the prices at Home are $p = p^* + \tau$ for consumers and $q = p^* + \tau + s$ for
producers, Foreign's producers and consumers both face $p^*$, and the world price $p^*(\tau, s)$,
given $\alpha$, clears the market for every policy pair: Home's imports $d(p; \alpha) - X(q)$ equal
Foreign's exports $X^*(p^*) - d^*(p^*)$.

Source: introduced here, for the economy of H. Horn, G. Maggi and R. W. Staiger, "Trade agreements
as endogenously incomplete contracts", American Economic Review 100 (2010), 394–419 (read in the
published article as posted by R. W. Staiger at Dartmouth College), Section I, pp. 397–399, with
the price relationships (1) and the market-clearing condition (2), and the demand shifter of
Section I.B, p. 400, which is stated there for technologies with positive and decreasing marginal
products, with the shifter parametrizing Home's demand $D(p; \alpha)$ rather than its utility, and
with a demand that rises with the shifter, $D_\alpha > 0$, which is not assumed here. -/
structure Economy where
  /-- Home's technology: the output from a given labor input. -/
  technology : ℝ → ℝ
  /-- Home's technology is concave. -/
  concaveOn_technology : ConcaveOn ℝ (Ici 0) technology
  /-- Home's supply at a producer price. -/
  supply : ℝ → ℝ
  /-- Home's profit at a producer price. -/
  profit : ℝ → ℝ
  /-- At a positive producer price, Home's supply and profit are the output and the profit of a
  profit-maximizing labor input. -/
  isProfitMax : ∀ q, 0 < q → ∃ L, 0 ≤ L ∧ supply q = technology L ∧
    profit q = q * technology L - L ∧ ∀ L', 0 ≤ L' → q * technology L' - L' ≤ profit q
  /-- Home's supply increases with the producer price. -/
  monotoneOn_supply : MonotoneOn supply (Ioi 0)
  /-- Home's profit increases with the producer price. -/
  monotoneOn_profit : MonotoneOn profit (Ioi 0)
  /-- Foreign's technology. -/
  foreignTechnology : ℝ → ℝ
  /-- Foreign's technology is concave. -/
  concaveOn_foreignTechnology : ConcaveOn ℝ (Ici 0) foreignTechnology
  /-- Foreign's supply at its price. -/
  foreignSupply : ℝ → ℝ
  /-- Foreign's profit at its price. -/
  foreignProfit : ℝ → ℝ
  /-- At a positive price, Foreign's supply and profit are the output and the profit of a
  profit-maximizing labor input. -/
  isProfitMax_foreign : ∀ q, 0 < q → ∃ L, 0 ≤ L ∧ foreignSupply q = foreignTechnology L ∧
    foreignProfit q = q * foreignTechnology L - L ∧
      ∀ L', 0 ≤ L' → q * foreignTechnology L' - L' ≤ foreignProfit q
  /-- Foreign's supply increases with its price. -/
  monotoneOn_foreignSupply : MonotoneOn foreignSupply (Ioi 0)
  /-- Foreign's profit increases with its price. -/
  monotoneOn_foreignProfit : MonotoneOn foreignProfit (Ioi 0)
  /-- Home's utility `utility α c` from consuming `c` units of the good, given the demand
  shifter `α`. -/
  utility : ℝ → ℝ → ℝ
  /-- Home's utility is concave in consumption. -/
  concaveOn_utility : ∀ α, ConcaveOn ℝ univ (utility α)
  /-- Home's demand `demand α p` at the consumer price `p`, given the demand shifter `α`. -/
  demand : ℝ → ℝ → ℝ
  /-- At a positive price, Home's demand maximizes utility net of expenditure. -/
  isUtilityMax : ∀ α p, 0 < p → ∀ c, utility α c - p * c ≤ utility α (demand α p) - p * demand α p
  /-- Home's demand decreases with the price. -/
  antitoneOn_demand : ∀ α, AntitoneOn (demand α) (Ioi 0)
  /-- Foreign's utility from consuming the good. -/
  foreignUtility : ℝ → ℝ
  /-- Foreign's utility is concave. -/
  concaveOn_foreignUtility : ConcaveOn ℝ univ foreignUtility
  /-- Foreign's demand at its price. -/
  foreignDemand : ℝ → ℝ
  /-- At a positive price, Foreign's demand maximizes utility net of expenditure. -/
  isUtilityMax_foreign : ∀ p, 0 < p → ∀ c,
    foreignUtility c - p * c ≤ foreignUtility (foreignDemand p) - p * foreignDemand p
  /-- Foreign's demand decreases with its price. -/
  antitoneOn_foreignDemand : AntitoneOn foreignDemand (Ioi 0)
  /-- The world price `worldPrice α τ s` under the tariff `τ` and the subsidy `s`, given the
  demand shifter `α`. -/
  worldPrice : ℝ → ℝ → ℝ → ℝ
  /-- The world price clears the market: Home's imports equal Foreign's exports. -/
  clears : ∀ α τ s, demand α (worldPrice α τ s + τ) - supply (worldPrice α τ s + τ + s) =
    foreignSupply (worldPrice α τ s) - foreignDemand (worldPrice α τ s)

namespace Economy

variable (E : Economy)

-- Home's consumer price `p = p* + τ`.
def consumerPrice (α τ s : ℝ) : ℝ := E.worldPrice α τ s + τ

-- Home's producer price `q = p* + τ + s`.
def producerPrice (α τ s : ℝ) : ℝ := E.worldPrice α τ s + τ + s

-- Home's imports `m = d(p) - X(q)`.
def imports (α τ s : ℝ) : ℝ :=
  E.demand α (E.consumerPrice α τ s) - E.supply (E.producerPrice α τ s)

-- A policy pair is nonprohibitive when Home's imports are positive.
def IsNonprohibitive (α τ s : ℝ) : Prop := 0 < E.imports α τ s

-- Home's consumer surplus `Γ(p) = u(d(p)) - p d(p)`.
def consumerSurplus (α p : ℝ) : ℝ := E.utility α (E.demand α p) - p * E.demand α p

-- Foreign's consumer surplus `Γ*(p*) = u*(d*(p*)) - p* d*(p*)`.
def foreignConsumerSurplus (p : ℝ) : ℝ :=
  E.foreignUtility (E.foreignDemand p) - p * E.foreignDemand p

/-- **Home's welfare in the Horn–Maggi–Staiger model.** In the Horn–Maggi–Staiger economy, with a
production externality $\sigma$ and a consumption externality $\gamma$ at Home, which individuals
ignore and which do not cross borders, Home's welfare in the sector under the tariff $\tau$ and the
subsidy $s$ is

$$
W(\tau, s) = \Gamma(p) + \Pi(q) + \tau m - s X(q) + \sigma X(q) - \gamma d(p; \alpha)
$$

at the prices $p = p^*(\tau, s) + \tau$ and $q = p + s$, where
$\Gamma(p) = u(d(p; \alpha); \alpha) - p d(p; \alpha)$ is Home's consumer surplus and
$m = d(p; \alpha) - X(q)$ Home's imports: the sum of consumer surplus, profit, tariff revenue net
of the subsidy's cost, and the externalities, valued as in the utility
$c_0 + u(c; \alpha) - \gamma \bar c + \sigma \bar X$ of Home's representative citizen, with
aggregate consumption $\bar c$ and production $\bar X$.

Source: introduced here, for Home's welfare $W(\tau, s)$ of H. Horn, G. Maggi and R. W. Staiger,
"Trade agreements as endogenously incomplete contracts", American Economic Review 100 (2010),
394–419 (read in the published article as posted by R. W. Staiger at Dartmouth College),
Section I, pp. 397–399, which is stated there with the consumer surplus
$\Gamma(p) = u(D(p)) - p D(p)$ of a utility that does not depend on the shifter (Section I.B,
p. 400, parametrizes the demand $D(p; \alpha)$ instead). -/
def homeWelfare (σ γ α τ s : ℝ) : ℝ :=
  E.consumerSurplus α (E.consumerPrice α τ s) + E.profit (E.producerPrice α τ s) +
    τ * E.imports α τ s - s * E.supply (E.producerPrice α τ s) +
    σ * E.supply (E.producerPrice α τ s) - γ * E.demand α (E.consumerPrice α τ s)

-- Foreign's welfare `W* = Γ*(p*) + Π*(p*)`.
def foreignWelfare (α τ s : ℝ) : ℝ :=
  E.foreignConsumerSurplus (E.worldPrice α τ s) + E.foreignProfit (E.worldPrice α τ s)

/-- **Global welfare in the Horn–Maggi–Staiger model.** In the Horn–Maggi–Staiger economy, global
welfare under the tariff $\tau$ and the subsidy $s$ is the sum $W^g(\tau, s) = W(\tau, s) +
W^*(\tau, s)$ of Home's welfare and Foreign's welfare
$W^*(\tau, s) = \Gamma^*(p^*) + \Pi^*(p^*)$, Foreign's consumer surplus
$\Gamma^*(p^*) = u^*(d^*(p^*)) - p^* d^*(p^*)$ and profit at the world price $p^* = p^*(\tau, s)$.

Source: introduced here, for the global welfare $W^G(\tau, s)$ of H. Horn, G. Maggi and
R. W. Staiger, "Trade agreements as endogenously incomplete contracts", American Economic Review
100 (2010), 394–419 (read in the published article as posted by R. W. Staiger at Dartmouth
College), Section I, p. 399, and Section I.A, p. 399, which is stated there with Home's consumer
surplus $\Gamma(p) = u(D(p)) - p D(p)$ of a utility that does not depend on the shifter
(Section I.B, p. 400, parametrizes the demand $D(p; \alpha)$ instead). -/
def globalWelfare (σ γ α τ s : ℝ) : ℝ := E.homeWelfare σ γ α τ s + E.foreignWelfare α τ s

/-- **Noncooperative policies in the Horn–Maggi–Staiger model.** In the Horn–Maggi–Staiger economy,
given the externalities $\sigma, \gamma$ and the demand shifter $\alpha$, a policy pair
$(\tau, s)$ is noncooperative if it is nonprohibitive, Home's imports being positive, and it
maximizes Home's welfare $W$ among the nonprohibitive policy pairs: it is Home's choice of tariff
and subsidy when no agreement constrains them, Foreign being passive in the sector.

Source: H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete
contracts", American Economic Review 100 (2010), 394–419 (read in the published article as posted
by R. W. Staiger at Dartmouth College), Section I.A, p. 400, where the noncooperative policies are
given by the first-order conditions (4) of Home's welfare, which is assumed concave, among the
nonprohibitive policies on which the source focuses (p. 398). -/
def IsNoncooperative (σ γ α τ s : ℝ) : Prop :=
  E.IsNonprohibitive α τ s ∧
    ∀ τ' s', E.IsNonprohibitive α τ' s' → E.homeWelfare σ γ α τ' s' ≤ E.homeWelfare σ γ α τ s

end Economy

/-- **The Horn–Maggi–Staiger model of trade agreements with contracting costs.** A
Horn–Maggi–Staiger economy in which Home's welfare $W$ and global welfare $W^g$ are concave in the
policy pair $(\tau, s)$ for all positive externalities $\sigma, \gamma$ and every demand shifter
$\alpha$, together with a probability distribution of the state $(\sigma, \gamma, \alpha)$, under
which almost surely $\sigma > 0$, $\gamma > 0$ and Home is a natural importer, its imports under
free trade being positive, $m(0, 0) > 0$; and the costs $c_s$ of including a state variable and
$c_p$ of including a policy variable in an agreement. The timing, in which an agreement is
drafted, the state is realized, and Home then chooses its policies subject to the agreement, which
is perfectly enforceable, enters through Home's choices under an agreement and optimal agreements,
not through the model itself.

Source: introduced here, for the model of H. Horn, G. Maggi and R. W. Staiger, "Trade agreements
as endogenously incomplete contracts", American Economic Review 100 (2010), 394–419 (read in the
published article as posted by R. W. Staiger at Dartmouth College), Section I, pp. 397–402 (the
natural importer, p. 399; the concavity of the welfare functions, Section I.A, p. 399; uncertainty
and timing, Section I.B, pp. 400–401; the costs of contracting, Section I.C, pp. 401–402), which
is stated there with a demand $D(p; \alpha)$ that rises with the shifter, $D_\alpha > 0$, not
assumed here, without saying whether the externalities' signs and the natural importer hold in
every state or almost surely, and with $W$ and $W^G$ concave in $(\tau, s)$ without saying for
which externalities and shifters; here they are concave for all positive externalities and every
shifter. -/
structure Model where
  /-- The economy. -/
  economy : Economy
  /-- Home's welfare is concave in the policies. -/
  concaveOn_homeWelfare : ∀ σ γ α, 0 < σ → 0 < γ →
    ConcaveOn ℝ univ fun x : ℝ × ℝ => economy.homeWelfare σ γ α x.1 x.2
  /-- Global welfare is concave in the policies. -/
  concaveOn_globalWelfare : ∀ σ γ α, 0 < σ → 0 < γ →
    ConcaveOn ℝ univ fun x : ℝ × ℝ => economy.globalWelfare σ γ α x.1 x.2
  /-- The distribution of the state `(σ, γ, α)`. -/
  stateDist : Measure (ℝ × ℝ × ℝ)
  /-- The distribution of the state is a probability measure. -/
  isProbabilityMeasure_stateDist : IsProbabilityMeasure stateDist
  /-- Both externalities are almost surely positive. -/
  ae_pos : ∀ᵐ x ∂stateDist, 0 < x.1 ∧ 0 < x.2.1
  /-- Home is almost surely a natural importer. -/
  ae_naturalImporter : ∀ᵐ x ∂stateDist, 0 < economy.imports x.2.2 0 0
  /-- The cost of including a state variable in an agreement. -/
  stateCost : ℝ
  /-- The cost of including a policy variable in an agreement. -/
  policyCost : ℝ

-- The state variables: the production externality `σ`, the consumption externality `γ` and the
-- demand shifter `α`.
inductive StateVar
  | sigma
  | gamma
  | alpha
  deriving DecidableEq

-- The value of a state variable at a state `(σ, γ, α)`.
def StateVar.eval : StateVar → ℝ × ℝ × ℝ → ℝ
  | sigma, x => x.1
  | gamma, x => x.2.1
  | alpha, x => x.2.2

-- A clause of an agreement: the value a policy variable must take, a function of the listed state
-- variables alone.
structure Clause where
  /-- The state variables the clause includes. -/
  vars : Finset StateVar
  /-- The value the clause prescribes in each state. -/
  value : ℝ × ℝ × ℝ → ℝ
  /-- The value depends only on the listed state variables. -/
  value_eq : ∀ x y, (∀ v ∈ vars, v.eval x = v.eval y) → value x = value y

/-- **Agreements in the Horn–Maggi–Staiger model.** An agreement imposes on each of Home's policy
variables, the tariff $\tau$ and the subsidy $s$, either no constraint or a separate equality
constraint, $\tau = g(\cdot)$ or $s = h(\cdot)$, whose right side is a function of a set of the
state variables $\sigma$, $\gamma$ and $\alpha$ that the agreement includes, a constant when the set
is empty.

Source: H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete
contracts", American Economic Review 100 (2010), 394–419 (read in the published article as posted
by R. W. Staiger at Dartmouth College), Section I.C, p. 401: the class of agreements that impose
separate equality constraints on $\tau$ and $s$. -/
structure Agreement where
  /-- The constraint on the tariff, if any. -/
  tariffClause : Option Clause
  /-- The constraint on the subsidy, if any. -/
  subsidyClause : Option Clause

namespace Agreement

variable (A : Agreement)

-- The state variables the agreement includes.
def stateVars : Finset StateVar :=
  A.tariffClause.elim ∅ Clause.vars ∪ A.subsidyClause.elim ∅ Clause.vars

-- The number of policy variables the agreement includes.
def numPolicyVars : ℕ :=
  (if A.tariffClause.isSome then 1 else 0) + (if A.subsidyClause.isSome then 1 else 0)

-- The policy pairs the agreement allows in a state.
def Allows (x : ℝ × ℝ × ℝ) (τ s : ℝ) : Prop :=
  (∀ c ∈ A.tariffClause, τ = c.value x) ∧ ∀ c ∈ A.subsidyClause, s = c.value x

/-- **The cost of writing an agreement.** With the costs $c_s$ of including a state variable and
$c_p$ of including a policy variable, an agreement that includes $n_s$ state variables, each
counted once however often it appears, and $n_p$ policy variables costs $C = c_s n_s + c_p n_p$.

Source: H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete
contracts", American Economic Review 100 (2010), 394–419 (read in the published article as posted
by R. W. Staiger at Dartmouth College), Section I.C, pp. 401–402. -/
def cost (cs cp : ℝ) : ℝ := cs * A.stateVars.card + cp * A.numPolicyVars

end Agreement

namespace Model

variable (M : Model)

/-- **Home's choice under an agreement in the Horn–Maggi–Staiger model.** Once the state
$(\sigma, \gamma, \alpha)$ is realized, a choice of Home under an agreement is a nonprohibitive
policy pair $(\tau, s)$, Home's imports being positive, that the agreement allows in that state and
that maximizes Home's welfare $W$ among the nonprohibitive policy pairs the agreement allows.

Source: H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete
contracts", American Economic Review 100 (2010), 394–419 (read in the published article as posted
by R. W. Staiger at Dartmouth College), Section I.B, p. 401: policies are chosen subject to the
constraints of the agreement once uncertainty is resolved, with the nonprohibitive policies of
Section I, p. 398, and Home's welfare of p. 399. -/
def IsHomeChoice (A : Agreement) (x : ℝ × ℝ × ℝ) (τ s : ℝ) : Prop :=
  M.economy.IsNonprohibitive x.2.2 τ s ∧ A.Allows x τ s ∧
    ∀ τ' s', M.economy.IsNonprohibitive x.2.2 τ' s' → A.Allows x τ' s' →
      M.economy.homeWelfare x.1 x.2.1 x.2.2 τ' s' ≤ M.economy.homeWelfare x.1 x.2.1 x.2.2 τ s

-- A choice rule of Home under an agreement: a policy pair for each state, which is Home's choice
-- in almost every state.
def IsChoiceRule (A : Agreement) (r : ℝ × ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ᵐ x ∂M.stateDist, M.IsHomeChoice A x (r x).1 (r x).2

-- Global welfare in each state under a choice rule.
def ruleWelfare (r : ℝ × ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  M.economy.globalWelfare x.1 x.2.1 x.2.2 (r x).1 (r x).2

/-- **Optimal agreements in the Horn–Maggi–Staiger model.** An agreement $A$, with a choice rule
$r$ of Home under $A$, a policy pair for each state that is Home's choice under $A$ in almost every
state, whose global welfare is integrable, is optimal if it maximizes expected global welfare net
of contracting costs: $E\,W^g(r) - C(A) \ge E\,W^g(r') - C(A')$ for every agreement $A'$ and
choice rule $r'$ of Home under $A'$ whose global welfare is integrable.

Source: introduced here, for the optimal agreements of H. Horn, G. Maggi and R. W. Staiger, "Trade
agreements as endogenously incomplete contracts", American Economic Review 100 (2010), 394–419
(read in the published article as posted by R. W. Staiger at Dartmouth College), Section I.D,
p. 402, which maximize the net global welfare $\Omega - C$, with $\Omega$ the expected global
welfare (p. 401), without saying how Home's choice is made when it is not unique or how the
expectation is taken; the choice rules and the integrability are introduced here. -/
def IsOptimalAgreement (A : Agreement) (r : ℝ × ℝ × ℝ → ℝ × ℝ) : Prop :=
  M.IsChoiceRule A r ∧ Integrable (M.ruleWelfare r) M.stateDist ∧
    ∀ (A' : Agreement) (r' : ℝ × ℝ × ℝ → ℝ × ℝ), M.IsChoiceRule A' r' →
      Integrable (M.ruleWelfare r') M.stateDist →
        (∫ x, M.ruleWelfare r' x ∂M.stateDist) - A'.cost M.stateCost M.policyCost ≤
          (∫ x, M.ruleWelfare r x ∂M.stateDist) - A.cost M.stateCost M.policyCost

end Model

end Domains.Economics.HornMaggiStaiger
