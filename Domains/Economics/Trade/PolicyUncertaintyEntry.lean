/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The Handley–Limão model of export entry under trade policy uncertainty

Handley and Limão's model of exporters from a small country deciding when to pay a sunk cost
to start exporting to a market whose tariff follows a Markov process:

* `Model`: CES demand with elasticity `σ > 1`, expenditure `E` and price index `P`, iceberg
  export costs `d`, the sunk entry cost `K`, the survival probability `β`, the tariffs
  `τ₀ ≤ τ₁ ≤ τ₂` of the three policy states and the probabilities `γ` and `λ₂` of the policy
  regime;
* `Model.demand`, `Model.operatingProfit`, `Model.price`, `Model.marketConditions` and
  `Model.profit`: demand, operating profit, the markup price, market conditions `a` and the
  operating profit `π(a, c) = a c^{1-σ}` at that price (`Model.operatingProfit_price`,
  `Model.operatingProfit_le_price`);
* `Model.deterministicCutoff`: the entry cutoff `c^D` when the state is not expected to change
  (`Model.le_deterministicCutoff_iff`);
* `Model.transition`, `Model.expectedValueAfterEntry`, `Model.SatisfiesBellman` and
  `Model.IsEntryCutoff`: the policy regime, the value of exporting after entry, the Bellman
  equation of a nonexporter and the entry cutoff `c^U` under uncertainty;
* `Model.omega`, `Model.spell` and `Model.uncertaintyFactor`: `ω`, `u(γ)` and the uncertainty
  factor `U(ω, γ)`.

## Implementation notes

The state of the economy that matters for entry is the policy state `m ∈ {0, 1, 2}`: exporters
come from a small country, so `E` and `P` stay fixed and each tariff `τ_m` gives one value
`a_m` of market conditions. Costs `c` are unit labor costs, the exporters' wage being `1`.
The probability `λ₂` is the field `lam₂`, `λ` being a keyword of Lean. The expectation over
future states is written with the powers of the transition matrix, the expected discounted sum
of future profits being the sum over `t ≥ 1` of `β ^ t` times the expected profit `t` periods
ahead.

## References

* K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
  China and the United States", American Economic Review 107(9) (2017), 2731–2783,
  Sections I.A–I.D.
-/

@[expose] public section

namespace Domains.Economics.PolicyUncertaintyEntry

open Matrix

/-- **Handley–Limão model of export entry under trade policy uncertainty.** An importing
country's consumers spend $E > 0$ on a CES aggregate of differentiated varieties, so a variety
sold at consumer price $p$ faces demand $q = E P^{\sigma - 1} p^{-\sigma}$, with $\sigma > 1$ and
$P > 0$ the CES price index (`Model.demand`). Exporters come from a small country: their entry
does not affect $E$ or $P$, and their wage is $1$.

A firm with unit labor cost $c$ faces iceberg export costs $d \ge 1$ and an ad valorem tariff
factor $\tau \ge 1$, receiving $p / \tau$ per unit, and maximizes its operating profit
$(p / \tau - d c) q$ (`Model.operatingProfit`); it charges $p = \tau d c \sigma / (\sigma - 1)$
(`Model.price`, `Model.operatingProfit_le_price`) and earns $\pi(a, c) = a c^{1 - \sigma}$
(`Model.profit`, `Model.operatingProfit_price`), where
$a = (\tau \sigma)^{-\sigma} ((\sigma - 1) P / d)^{\sigma - 1} E$ (`Model.marketConditions`).
Exporting requires a sunk cost $K > 0$; there are no per-period fixed costs, and an exporter
survives each period with probability $\beta \in (0, 1)$.

The tariff follows a Markov process over three states $m = 0, 1, 2$ with tariffs
$\tau_0 \le \tau_1 \le \tau_2$: states $0$ and $2$ are absorbing, and from state $1$ the policy
changes with probability $\gamma \in [0, 1]$, moving to state $2$ with probability
$\lambda_2 \in [0, 1]$ and to state $0$ with probability $1 - \lambda_2$ (`Model.transition`).
With $E$ and $P$ fixed, each tariff $\tau_m$ gives one value $a_m$ of market conditions.

At the start of each period firms observe the state $s$, which determines market conditions
$a_s$. The expected value of exporting after entry is
$\Pi^e(a_s, c) = \pi(a_s, c) + \mathbb E_s \sum_{t \ge 1} \beta^t \pi(a_{s_t}, c)$
(`Model.expectedValueAfterEntry`). If the state is not expected to change, a firm enters if and
only if $c \le c_s^D = [a_s / ((1 - \beta) K)]^{1/(\sigma - 1)}$, the cost at which
$\pi(a_s, c) / (1 - \beta) = K$ (`Model.deterministicCutoff`, `Model.le_deterministicCutoff_iff`).
A nonexporter chooses between entering now and waiting; its value satisfies the Bellman equation
$\Pi(a_s, c) = \max\{\Pi^e(a_s, c) - K, \beta \mathbb E_s \Pi(a_{s'}, c)\}$
(`Model.SatisfiesBellman`), and the entry cutoff $c_s^U$ in state $s$ is the cost at which the two
terms are equal (`Model.IsEntryCutoff`). Finally $\omega = (\tau_2 / \tau_1)^{-\sigma}$ is the
ratio of operating profits in the high state to those in the intermediate state (`Model.omega`),
$u(\gamma) = \gamma \lambda_2 \beta / (1 - \beta)$, which Handley and Limão interpret as the average
spell that a firm starting in the intermediate state expects to spend under the high tariff
(`Model.spell`), and
$U(\omega, \gamma) = [(1 + u(\gamma) \omega) / (1 + u(\gamma))]^{1/(\sigma - 1)}$ the uncertainty
factor (`Model.uncertaintyFactor`).

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), 2731–2783, Section I.A
(demand, supply, pricing and profit (1)), Section I.B (timing, value of exporting (2),
deterministic cutoff (3), Bellman equation (4) and cutoff condition (5)), Section I.C (the
three-state policy regime and footnote 7) and Section I.D (the small-exporter assumption and the
definitions in (6)–(7)). The positivity of the expenditure $E$ and of the price index $P$ is
implicit there. -/
structure Model where
  /-- The elasticity of substitution between varieties. -/
  σ : ℝ
  /-- The elasticity of substitution exceeds `1`. -/
  one_lt_σ : 1 < σ
  /-- The importer's expenditure on the differentiated varieties. -/
  E : ℝ
  /-- The expenditure is positive. -/
  E_pos : 0 < E
  /-- The importer's CES price index. -/
  P : ℝ
  /-- The price index is positive. -/
  P_pos : 0 < P
  /-- The iceberg export cost factor. -/
  d : ℝ
  /-- The export cost factor is at least `1`. -/
  one_le_d : 1 ≤ d
  /-- The sunk cost of starting to export. -/
  K : ℝ
  /-- The sunk cost is positive. -/
  K_pos : 0 < K
  /-- The probability that an exporter survives each period. -/
  β : ℝ
  /-- The survival probability is positive. -/
  β_pos : 0 < β
  /-- The survival probability is less than `1`. -/
  β_lt_one : β < 1
  /-- The ad valorem tariff factor of each policy state `m = 0, 1, 2`. -/
  τ : Fin 3 → ℝ
  /-- Every tariff factor is at least `1`. -/
  one_le_τ : ∀ m, 1 ≤ τ m
  /-- The tariff of state `0` is at most that of state `1`. -/
  τ_zero_le_one : τ 0 ≤ τ 1
  /-- The tariff of state `1` is at most that of state `2`. -/
  τ_one_le_two : τ 1 ≤ τ 2
  /-- The probability that the policy changes in state `1`. -/
  γ : ℝ
  /-- The probability of a policy change is nonnegative. -/
  γ_nonneg : 0 ≤ γ
  /-- The probability of a policy change is at most `1`. -/
  γ_le_one : γ ≤ 1
  /-- The probability that a policy change from state `1` leads to state `2`. -/
  lam₂ : ℝ
  /-- The probability of moving to state `2` is nonnegative. -/
  lam₂_nonneg : 0 ≤ lam₂
  /-- The probability of moving to state `2` is at most `1`. -/
  lam₂_le_one : lam₂ ≤ 1

namespace Model

variable (M : Model)

/-- **CES demand.** The demand `E P^{σ-1} p^{-σ}` for a variety sold at consumer price `p`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.A. -/
noncomputable def demand (p : ℝ) : ℝ :=
  M.E * M.P ^ (M.σ - 1) * p ^ (-M.σ)

/-- **Operating profit from exporting.** For a tariff factor `τ`, a unit labor cost `c` and a
consumer price `p`, the operating profit `(p / τ - d c) q` of an exporter selling the demand
`q` at `p`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.A. -/
noncomputable def operatingProfit (τ c p : ℝ) : ℝ :=
  (p / τ - M.d * c) * M.demand p

/-- **Markup price.** For a tariff factor `τ` and a unit labor cost `c`, the consumer price
`τ d c σ / (σ - 1)`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.A. -/
noncomputable def price (τ c : ℝ) : ℝ :=
  τ * M.d * c * M.σ / (M.σ - 1)

/-- **Market conditions.** For a tariff factor `τ`, the value
`a = (τ σ)^{-σ} ((σ - 1) P / d)^{σ - 1} E` that summarizes the conditions an exporter faces.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.A. -/
noncomputable def marketConditions (τ : ℝ) : ℝ :=
  (τ * M.σ) ^ (-M.σ) * ((M.σ - 1) * M.P / M.d) ^ (M.σ - 1) * M.E

/-- **Operating profit at the markup price.** For market conditions `a` and a unit labor cost
`c`, the operating profit `π(a, c) = a c^{1-σ}`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.A, equation
(1). -/
noncomputable def profit (a c : ℝ) : ℝ :=
  a * c ^ (1 - M.σ)

/-- **Market conditions of a policy state.** The value `a_m` of market conditions under the
tariff `τ_m` of state `m`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.D. -/
noncomputable def stateConditions (m : Fin 3) : ℝ :=
  M.marketConditions (M.τ m)

/-- **The markup price earns `π(a, c)`.** For a tariff factor `τ ≥ 1` and a unit labor cost
`c > 0`, the operating profit at the markup price `τ d c σ / (σ - 1)` is `a c^{1-σ}`, with `a`
the market conditions under `τ`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.A, equation
(1). -/
theorem operatingProfit_price {τ c : ℝ} (hτ : 1 ≤ τ) (hc : 0 < c) :
    M.operatingProfit τ c (M.price τ c) = M.profit (M.marketConditions τ) c := by
  obtain ⟨t, ht, hσt⟩ : ∃ t, 0 < t ∧ M.σ = t + 1 := ⟨M.σ - 1, by linarith [M.one_lt_σ], by ring⟩
  have hτ0 : 0 < τ := by linarith
  have hd : 0 < M.d := by linarith [M.one_le_d]
  have hP := M.P_pos
  unfold operatingProfit demand price profit marketConditions
  rw [hσt]
  simp only [add_sub_cancel_right, show (1 : ℝ) - (t + 1) = -t by ring]
  have hk : 0 < M.d * c / t := by positivity
  have hprice : τ * M.d * c * (t + 1) / t = (τ * (t + 1)) * (M.d * c / t) := by
    field_simp
  have hmargin : τ * M.d * c * (t + 1) / t / τ - M.d * c = M.d * c / t := by
    field_simp
    ring
  rw [hmargin, hprice, Real.mul_rpow (by positivity) hk.le]
  rw [Real.rpow_neg hk.le, Real.rpow_add hk, Real.rpow_one, Real.rpow_neg hc.le,
    Real.div_rpow (by positivity) ht.le, Real.mul_rpow hd.le hc.le,
    Real.div_rpow (by positivity) hd.le, Real.mul_rpow ht.le hP.le]
  have h1 : 0 < M.d ^ t := Real.rpow_pos_of_pos hd t
  have h2 : 0 < c ^ t := Real.rpow_pos_of_pos hc t
  have h3 : 0 < t ^ t := Real.rpow_pos_of_pos ht t
  field_simp

/-- **The markup price maximizes operating profit.** For a tariff factor `τ ≥ 1`, a unit labor
cost `c > 0` and every consumer price `p > 0`, the operating profit at `p` is at most the
operating profit at the markup price `τ d c σ / (σ - 1)`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.A. -/
theorem operatingProfit_le_price {τ c p : ℝ} (hτ : 1 ≤ τ) (hc : 0 < c) (hp : 0 < p) :
    M.operatingProfit τ c p ≤ M.operatingProfit τ c (M.price τ c) := by
  obtain ⟨t, ht, hσt⟩ : ∃ t, 0 < t ∧ M.σ = t + 1 := ⟨M.σ - 1, by linarith [M.one_lt_σ], by ring⟩
  have hτ0 : 0 < τ := by linarith
  have hd : 0 < M.d := by linarith [M.one_le_d]
  have hq0 : 0 < M.price τ c := by
    unfold price
    rw [hσt]
    simp only [add_sub_cancel_right]
    positivity
  set q := M.price τ c with hq
  set x := p / q with hxdef
  have hx : 0 < x := div_pos hp hq0
  have hpx : p = x * q := by rw [hxdef]; field_simp
  have hqform : q = τ * M.d * c * (t + 1) / t := by rw [hq]; unfold price; rw [hσt]; ring_nf
  have hmq : q / τ - M.d * c = M.d * c / t := by
    rw [hqform]
    field_simp
    ring
  have hmp : p / τ - M.d * c = M.d * c / t * (1 + (t + 1) * (x - 1)) := by
    rw [hpx, hqform]
    field_simp
    ring
  have hb : 1 + (t + 1) * (x - 1) ≤ x ^ (t + 1) := by
    have h := one_add_mul_self_le_rpow_one_add (s := x - 1) (by linarith) (p := t + 1)
      (by linarith)
    simpa using h
  have hpq : p ^ (-(t + 1)) = x ^ (-(t + 1)) * q ^ (-(t + 1)) := by
    rw [hpx, Real.mul_rpow hx.le hq0.le]
  have hxx : x ^ (t + 1) * x ^ (-(t + 1)) = 1 := by
    rw [← Real.rpow_add hx]
    simp
  have hxneg : 0 ≤ x ^ (-(t + 1)) := (Real.rpow_pos_of_pos hx _).le
  have key : (1 + (t + 1) * (x - 1)) * x ^ (-(t + 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hb hxneg).trans_eq hxx
  have hA : 0 ≤ M.d * c / t * (M.E * M.P ^ (t + 1 - 1)) * q ^ (-(t + 1)) := by
    have := M.E_pos
    have := M.P_pos
    positivity
  unfold operatingProfit demand
  rw [hmp, hmq, hσt, hpq]
  calc M.d * c / t * (1 + (t + 1) * (x - 1)) *
        (M.E * M.P ^ (t + 1 - 1) * (x ^ (-(t + 1)) * q ^ (-(t + 1))))
      = M.d * c / t * (M.E * M.P ^ (t + 1 - 1)) * q ^ (-(t + 1)) *
          ((1 + (t + 1) * (x - 1)) * x ^ (-(t + 1))) := by ring
    _ ≤ M.d * c / t * (M.E * M.P ^ (t + 1 - 1)) * q ^ (-(t + 1)) * 1 :=
        mul_le_mul_of_nonneg_left key hA
    _ = M.d * c / t * (M.E * M.P ^ (t + 1 - 1) * q ^ (-(t + 1))) := by ring

/-- **Deterministic entry cutoff.** For market conditions `a`, the cost
`c^D = (a / ((1 - β) K))^{1/(σ-1)}`, at which the present value `π(a, c) / (1 - β)` of operating
profits equals the sunk cost `K`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.B, equation
(3). -/
noncomputable def deterministicCutoff (a : ℝ) : ℝ :=
  (a / ((1 - M.β) * M.K)) ^ (1 / (M.σ - 1))

/-- **Entry when the state is not expected to change.** For market conditions `a > 0` and a unit
labor cost `c > 0`, the present value `π(a, c) / (1 - β)` of operating profits is at least the
sunk cost `K` if and only if `c ≤ c^D`, and it equals `K` at `c = c^D`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.B, equation
(3). -/
theorem le_deterministicCutoff_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (M.K ≤ M.profit a c / (1 - M.β) ↔ c ≤ M.deterministicCutoff a) ∧
      M.profit a (M.deterministicCutoff a) / (1 - M.β) = M.K := by
  obtain ⟨t, ht, hσt⟩ : ∃ t, 0 < t ∧ M.σ = t + 1 := ⟨M.σ - 1, by linarith [M.one_lt_σ], by ring⟩
  have hβ : 0 < 1 - M.β := sub_pos.mpr M.β_lt_one
  have hK := M.K_pos
  have hD0 : 0 < a / ((1 - M.β) * M.K) := by positivity
  unfold profit deterministicCutoff
  rw [hσt]
  simp only [add_sub_cancel_right, show (1 : ℝ) - (t + 1) = -t by ring]
  have hct0 : 0 < c ^ t := Real.rpow_pos_of_pos hc t
  constructor
  · rw [Real.rpow_neg hc.le, one_div, Real.le_rpow_inv_iff_of_pos hc.le hD0.le ht]
    have e : a * (c ^ t)⁻¹ / (1 - M.β) = a / ((1 - M.β) * c ^ t) := by field_simp
    rw [e, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
      show M.K * ((1 - M.β) * c ^ t) = c ^ t * ((1 - M.β) * M.K) by ring]
  · rw [← Real.rpow_mul hD0.le, one_div, inv_mul_eq_div, show -t / t = -1 by field_simp,
      Real.rpow_neg_one]
    field_simp

/-- **Transition matrix of the policy regime.** The probability of moving from policy state `m`
to state `m'`: states `0` and `2` are absorbing, and from state `1` the policy stays with
probability `1 - γ`, moves to state `2` with probability `γ λ₂` and to state `0` with probability
`γ (1 - λ₂)`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.C. -/
def transition : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
    M.γ * (1 - M.lam₂), 1 - M.γ, M.γ * M.lam₂;
    0, 0, 1]

/-- **Expected value of exporting after entry.** For a policy state `s` and a unit labor cost
`c`, the operating profit `π(a_s, c)` plus the expected discounted operating profits of later
periods, `∑_{t ≥ 1} β ^ t 𝔼_s π(a_{s_t}, c)`, with the expectation `t` periods ahead taken under
the `t`-th power of the transition matrix.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.B, equation
(2). -/
noncomputable def expectedValueAfterEntry (s : Fin 3) (c : ℝ) : ℝ :=
  M.profit (M.stateConditions s) c +
    ∑' t : ℕ, M.β ^ (t + 1) *
      ∑ s' : Fin 3, (M.transition ^ (t + 1)) s s' * M.profit (M.stateConditions s') c

/-- **Bellman equation of a nonexporter.** A function `V` of the policy state and the unit labor
cost satisfies `V(s, c) = max {Πᵉ(a_s, c) - K, β 𝔼_s V(s', c)}`: the larger of the value of
entering now and the discounted expected value of waiting.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.B, equation
(4). -/
def SatisfiesBellman (V : Fin 3 → ℝ → ℝ) : Prop :=
  ∀ s c, V s c = max (M.expectedValueAfterEntry s c - M.K)
    (M.β * ∑ s' : Fin 3, M.transition s s' * V s' c)

/-- **Entry cutoff under uncertainty.** Given a value function `V` of a nonexporter, a cost `c`
is an entry cutoff in policy state `s` when the two terms of the Bellman equation are equal at
`c`: `Πᵉ(a_s, c) - K = β 𝔼_s V(s', c)`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.B, equation
(5). -/
def IsEntryCutoff (V : Fin 3 → ℝ → ℝ) (s : Fin 3) (c : ℝ) : Prop :=
  M.expectedValueAfterEntry s c - M.K = M.β * ∑ s' : Fin 3, M.transition s s' * V s' c

/-- **Profit ratio of the high state.** `ω = (τ₂ / τ₁)^{-σ}`, the ratio of operating profits in
state `2` to those in state `1`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.D. -/
noncomputable def omega : ℝ :=
  (M.τ 2 / M.τ 1) ^ (-M.σ)

/-- **The spell term of the uncertainty factor.** `u(γ) = γ λ₂ β / (1 - β)`, which Handley and
Limão interpret as the average spell that a firm starting in state `1` expects to spend under the
tariff of state `2`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.D. -/
noncomputable def spell (γ : ℝ) : ℝ :=
  γ * M.lam₂ * M.β / (1 - M.β)

/-- **Uncertainty factor.** `U(ω, γ) = ((1 + u(γ) ω) / (1 + u(γ)))^{1/(σ-1)}`.

Source: K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for
China and the United States", American Economic Review 107(9) (2017), Section I.D, equation
(7). -/
noncomputable def uncertaintyFactor (ω γ : ℝ) : ℝ :=
  ((1 + M.spell γ * ω) / (1 + M.spell γ)) ^ (1 / (M.σ - 1))

end Model

end Domains.Economics.PolicyUncertaintyEntry
