/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A production network with entry and love of variety

There are `N` industries and one factor, labor, in unit supply and used as the numeraire. A
representative household has a CES utility over the industries' composite goods. Industry `k` has a
mass `M k` of varieties, indexed by `[0, M k]`; its composite good is a CES aggregate of the
varieties times `M k ^ (-φ k)`, the love-of-variety effect. A firm of industry `k` pays a fixed
labor cost `f k` and then produces with a CES technology in its labor and in the composites of the
industries it buys from. A markup function `μ M z` gives each industry's markup over marginal
cost. A general equilibrium given the masses `M`, the productivities `z` and the markups clears all
markets with cost-minimizing firms and a utility-maximizing household. The supplier and consumer
centralities are the matrix expressions in the masses and markups that the source calls `β̃` and
`α̃`.

## Main definitions

* `Domains.Economics.InputOutput.LoveOfVarietyEconomy.Economy`: the economy
  `(β, Ω, α, ε, σ, f, φ)`.
* `Domains.Economics.InputOutput.LoveOfVarietyEconomy.Economy.IsGeneralEquilibrium`: a general
  equilibrium given `M`, `z` and `μ`.
* `Domains.Economics.InputOutput.LoveOfVarietyEconomy.Economy.supplierCentrality` and
  `Domains.Economics.InputOutput.LoveOfVarietyEconomy.Economy.consumerCentrality`.

## Implementation notes

The source integrates `di` over the set of varieties of an industry, of mass `M k`, without naming
it; here the varieties of industry `k` are the points of `[0, M k]` with Lebesgue measure.
Integrals in Lean are `0` for a function that is not integrable, so the definition of an
equilibrium requires the integrability of every integrand and quantifies over deviations only among
plans whose integrands are integrable. The displayed CES formulas are undefined at `σ = 1`, which
the source treats as the Cobb–Douglas limit; the economy here has `σ ≠ 1`. For `σ < 1` the
exponent `(σ - 1) / σ` of a quantity is negative and Lean's `0 ^ r` is `0` for `r < 0`, so `ces`
takes its limit value `0` when a good with a positive weight has quantity `0`; the utility and the
production function inherit it, which is what keeps cost minimization and utility maximization
meaningful for `σ < 1`. The source gives its
government no tax or transfer, so its balanced-budget condition has no content and is not stated.

## References

* [D. Baqaee, *Cascading failures in production networks*, working-paper version (§2, pp. 6–9;
  §3, Definitions 3.1 and 3.2, pp. 10–11)][baqaee2016cascading]
-/

@[expose] public section

open MeasureTheory Matrix

namespace Domains.Economics.InputOutput.LoveOfVarietyEconomy

open scoped Classical in
/-- **CES aggregator.** `ces σ a x = (∑ i, a i ^ (1 / σ) * x i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))`
for weights `a` and quantities `x`, with its limit value at a zero quantity; the household's
utility and the firms' technology take this form. It is meaningful for `σ ≠ 1` and nonnegative `a`
and `x`.

The limit value matters for `σ < 1`. There `(σ - 1) / σ < 0`, and in Lean `0 ^ r = 0` for `r < 0`,
so a good with a zero quantity would add `0` to the sum instead of `+∞` and dropping a good would
raise the aggregate. As the quantity of a good with positive weight tends to `0`, the sum tends to
`+∞` and the aggregate, whose exponent `σ / (σ - 1)` is negative, tends to `0`; so `ces` is `0`
when `σ < 1` and some good with a positive weight has quantity `0`. For `σ > 1` a zero quantity
contributes `0` to the sum, which is the limit, and the formula is used as it stands.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, pp. 6–7)][baqaee2016cascading],
the household's utility and the firm's production function; the aggregator itself and its value at
a zero quantity for `σ < 1` are introduced here. -/
noncomputable def ces {ι : Type*} [Fintype ι] (σ : ℝ) (a x : ι → ℝ) : ℝ :=
  if σ < 1 ∧ ∃ i, 0 < a i ∧ x i = 0 then 0
  else (∑ i, a i ^ (1 / σ) * x i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- **Industry composite with love of variety.** For a mass `M` of varieties indexed by `[0, M]`
and quantities `c i` of the varieties, the composite is
`(M ^ (-φ) * ∫ i in [0, M], c i ^ ((ε - 1) / ε)) ^ (ε / (ε - 1))`. The exponent `φ` sets the
love-of-variety effect: `φ = 0` is the Dixit–Stiglitz composite and `φ = 1 / ε` removes love of
variety (`varietyComposite_const_dixitStiglitz`, `varietyComposite_const_noLoveOfVariety`).

Source: [D. Baqaee, *Cascading failures in production networks* (§2, pp. 6–7)][baqaee2016cascading],
the industry composite `c_k` and the composite input `x(k, i, l)`. The source writes the integral
over the set of varieties as `∫_{M_k}` there and as `∫^{M_k}` in Definition 2.3 (p. 9) and does not
name the set; taking it to be `[0, M k]` with Lebesgue measure is a choice made here. -/
noncomputable def varietyComposite (ε φ M : ℝ) (c : ℝ → ℝ) : ℝ :=
  (M ^ (-φ) * ∫ i in Set.Icc 0 M, c i ^ ((ε - 1) / ε)) ^ (ε / (ε - 1))

/-- **The composite of equal quantities.** For `ε > 1`, a mass `M > 0` of varieties and the same
quantity `a ≥ 0` of each, the composite is `M ^ ((1 - φ) * ε / (ε - 1)) * a`.

Source: derived here from the definition of `varietyComposite`; [D. Baqaee, *Cascading failures in
production networks* (§2, p. 6)][baqaee2016cascading] states only the cases `φ = 0` and
`φ = 1 / ε`, without computing the composite. -/
theorem varietyComposite_const {ε φ M a : ℝ} (hε : 1 < ε) (hM : 0 < M) (ha : 0 ≤ a) :
    varietyComposite ε φ M (fun _ => a) = M ^ ((1 - φ) * ε / (ε - 1)) * a := by
  have hε0 : 0 < ε := by linarith
  have hε1 : ε - 1 ≠ 0 := by linarith
  unfold varietyComposite
  rw [setIntegral_const, Real.volume_real_Icc_of_le hM.le, sub_zero, smul_eq_mul,
    ← mul_assoc, ← Real.rpow_add_one hM.ne' (-φ), neg_add_eq_sub,
    Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg ha _), ← Real.rpow_mul hM.le,
    ← Real.rpow_mul ha]
  congr 2
  · ring
  · field_simp
    simp

/-- **Love of variety, Dixit–Stiglitz case.** For `ε > 1`, `φ = 0`, a mass `M > 0` and the same
quantity `a ≥ 0` of each variety, the composite is `M ^ (ε / (ε - 1)) * a`.

Source: derived here from `varietyComposite_const`; [D. Baqaee, *Cascading failures in production
networks* (§2, pp. 6–7)][baqaee2016cascading] calls the case `φ = 0` the standard Dixit–Stiglitz
demand system. -/
theorem varietyComposite_const_dixitStiglitz {ε M a : ℝ} (hε : 1 < ε) (hM : 0 < M)
    (ha : 0 ≤ a) : varietyComposite ε 0 M (fun _ => a) = M ^ (ε / (ε - 1)) * a := by
  rw [varietyComposite_const hε hM ha, sub_zero, one_mul]

/-- **No love of variety.** For `ε > 1`, `φ = 1 / ε`, a mass `M > 0` and the same quantity `a ≥ 0`
of each variety, the composite is the total quantity `M * a`: it does not depend on the number of
varieties beyond their total.

Source: derived here from `varietyComposite_const`; [D. Baqaee, *Cascading failures in production
networks* (§2, p. 6)][baqaee2016cascading] states that `φ = 1 / ε` removes the love-of-variety
effect. -/
theorem varietyComposite_const_noLoveOfVariety {ε M a : ℝ} (hε : 1 < ε) (hM : 0 < M)
    (ha : 0 ≤ a) : varietyComposite ε (1 / ε) M (fun _ => a) = M * a := by
  have hε0 : 0 < ε := by linarith
  have hε1 : ε - 1 ≠ 0 := by linarith
  rw [varietyComposite_const hε hM ha]
  have : (1 - 1 / ε) * ε / (ε - 1) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- **Economy.** An economy with `N` industries is a tuple `(β, Ω, α, ε, σ, f, φ)` of household
tastes `β`, input-output share parameters `Ω`, labor intensities `α`, industrial elasticities of
substitution `ε`, the cross-industry elasticity of substitution `σ`, fixed costs `f` and
love-of-variety parameters `φ`, with `σ > 0`, `ε k > 1` and `β k ≥ 0`. Labor is in unit supply and
is the numeraire.

The definition page "Production network with entry and love of variety" states only the ranges of
`σ`, `ε` and `β`. Four more are assumed: `α k > 0`, as in
the source, `σ ≠ 1`, because the displayed CES formulas are undefined at `σ = 1`, and `Ω k l ≥ 0`
and `f k ≥ 0` for the real powers `Ω k l ^ (1 / σ)` and for a cost. The vector `φ` is unrestricted,
as in the source.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, Definition 2.1, p. 8, and
p. 7)][baqaee2016cascading]; `α k > 0` is stated on p. 7. The source does not state a range for
`Ω`, `f` or `φ` and treats `σ = 1` as a Cobb–Douglas limit (§3, p. 10). -/
structure Economy (N : ℕ) where
  /-- The household's taste parameters `β k`. -/
  β : Fin N → ℝ
  /-- The input-output share parameters `ω k l`. -/
  Ω : Matrix (Fin N) (Fin N) ℝ
  /-- The industrial labor-intensity parameters `α k`. -/
  α : Fin N → ℝ
  /-- The industrial elasticities of substitution `ε k`. -/
  ε : Fin N → ℝ
  /-- The cross-industry elasticity of substitution `σ`. -/
  σ : ℝ
  /-- The fixed costs `f k`, in units of labor. -/
  f : Fin N → ℝ
  /-- The love-of-variety parameters `φ k`. -/
  φ : Fin N → ℝ
  β_nonneg : ∀ k, 0 ≤ β k
  Ω_nonneg : ∀ k l, 0 ≤ Ω k l
  α_pos : ∀ k, 0 < α k
  one_lt_ε : ∀ k, 1 < ε k
  σ_pos : 0 < σ
  σ_ne_one : σ ≠ 1
  f_nonneg : ∀ k, 0 ≤ f k

/-- **Allocation.** Prices, the wage and quantities of a production network with varieties
`[0, M k]` in each industry `k`: `price k i` is `p(k, i)`, `cons k i` the household's consumption
`c(k, i)`, `output k i` the output `y(k, i)`, `labor k i` the labor `l(k, i)` and
`input k i l j` the input `x(k, i, l, j)` that firm `i` of industry `k` buys from firm `j` of
industry `l`.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, Definition 2.2,
p. 8)][baqaee2016cascading], which lists the prices, the wage, the input demands, outputs,
consumptions and labor demands that make up a general equilibrium. -/
structure Allocation (N : ℕ) where
  /-- The price `p(k, i)` of firm `i` of industry `k`. -/
  price : Fin N → ℝ → ℝ
  /-- The wage `w`. -/
  wage : ℝ
  /-- The household's consumption `c(k, i)` from firm `i` of industry `k`. -/
  cons : Fin N → ℝ → ℝ
  /-- The output `y(k, i)`. -/
  output : Fin N → ℝ → ℝ
  /-- The labor `l(k, i)` used to produce. -/
  labor : Fin N → ℝ → ℝ
  /-- The input `x(k, i, l, j)` of firm `i` of industry `k` from firm `j` of industry `l`. -/
  input : Fin N → ℝ → Fin N → ℝ → ℝ

/-- **Cost of a firm's labor and inputs.** `inputCost M p w l x` is `w * l` plus the sum over
industries `m` of `∫ j in [0, M m], p m j * x m j`, the cost at wage `w` and prices `p` of the
labor `l` and the inputs `x`.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, p. 7)][baqaee2016cascading],
the cost terms of the firm's profit, `∑ l, ∫ p(l, j) x(k, i, l, j) dj + w l(k, i)` (the source
writes the labor as `h(k, i)` there and `l(k, i)` in the technology). -/
noncomputable def inputCost {N : ℕ} (M : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (w l : ℝ)
    (x : Fin N → ℝ → ℝ) : ℝ :=
  w * l + ∑ m, ∫ j in Set.Icc 0 (M m), p m j * x m j

/-- **Expenditure of the household.** `expenditure M p c` is the sum over industries `k` of
`∫ i in [0, M k], p k i * c k i`, the left side of the household's budget.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, p. 7)][baqaee2016cascading],
the household's budget. -/
noncomputable def expenditure {N : ℕ} (M : Fin N → ℝ) (p c : Fin N → ℝ → ℝ) : ℝ :=
  ∑ k, ∫ i in Set.Icc 0 (M k), p k i * c k i

namespace Economy

variable {N : ℕ} (E : Economy N)

/-- **Utility of the household.** The CES utility `(∑ k, β k ^ (1 / σ) * c_k ^ ((σ - 1) / σ))
^ (σ / (σ - 1))` of the industry composites `c_k` of the consumption `c k i` of the varieties
`i ∈ [0, M k]`, through `ces`: for `σ < 1` it is `0` when some industry with a positive taste `β k`
has a zero composite, which is the limit of the formula as that composite tends to `0`.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, p. 6)][baqaee2016cascading],
the household's utility and the composite consumption good of industry `k`; the value at a zero
composite for `σ < 1` is introduced here (see `ces`). -/
noncomputable def utility (M : Fin N → ℝ) (c : Fin N → ℝ → ℝ) : ℝ :=
  ces E.σ E.β fun k => varietyComposite (E.ε k) (E.φ k) (M k) (c k)

/-- **Production function.** The output of a firm of industry `k` with productivity `z k` from
labor `l` and inputs `x m j` of the varieties `j ∈ [0, M m]` of each industry `m`:
`(α k ^ (1 / σ) * (z k * l) ^ ((σ - 1) / σ) + ∑ m, Ω k m ^ (1 / σ) * x_m ^ ((σ - 1) / σ))
^ (σ / (σ - 1))`, where `x_m` is the composite of the varieties of industry `m`. It is `ces` over
the labor, with weight `α k` and quantity `z k * l`, and the composites of the industries, with
weights `Ω k m`: for `σ < 1` it is `0` when the labor is `0` (and `α k > 0`) or when the composite
of an industry with a positive `Ω k m` is `0`, which is the limit of the formula, so that
production without labor has no output.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, pp. 7–8)][baqaee2016cascading],
the production function and the composite intermediate input `x(k, i, l)`; the value at a zero
labor or composite for `σ < 1` is introduced here (see `ces`). -/
noncomputable def production (M z : Fin N → ℝ) (k : Fin N) (l : ℝ) (x : Fin N → ℝ → ℝ) : ℝ :=
  ces E.σ (fun o => Option.elim o (E.α k) (E.Ω k))
    (fun o => Option.elim o (z k * l) (fun m => varietyComposite (E.ε m) (E.φ m) (M m) (x m)))

/-- **Admissible input plan.** A labor `l ≥ 0` and inputs `x` with `x m j ≥ 0` on `[0, M m]` such
that the integrals of the composite, `x m j ^ ((ε m - 1) / ε m)`, and of the expenditure, `p m j *
x m j`, over `[0, M m]` exist.

Source: introduced here; [D. Baqaee, *Cascading failures in production networks*
(§2, pp. 6–8)][baqaee2016cascading] does not state the integrability its integrals need. -/
def IsInputPlan (M : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (l : ℝ) (x : Fin N → ℝ → ℝ) : Prop :=
  0 ≤ l ∧ ∀ m, (∀ j ∈ Set.Icc 0 (M m), 0 ≤ x m j) ∧
    IntegrableOn (fun j => x m j ^ ((E.ε m - 1) / E.ε m)) (Set.Icc 0 (M m)) ∧
    IntegrableOn (fun j => p m j * x m j) (Set.Icc 0 (M m))

/-- **Admissible consumption plan.** Consumption `c k i ≥ 0` on `[0, M k]` such that the integrals
of the composite, `c k i ^ ((ε k - 1) / ε k)`, and of the expenditure, `p k i * c k i`, over
`[0, M k]` exist.

Source: introduced here; [D. Baqaee, *Cascading failures in production networks*
(§2, pp. 6–8)][baqaee2016cascading] does not state the integrability its integrals need. -/
def IsConsumptionPlan (M : Fin N → ℝ) (p c : Fin N → ℝ → ℝ) : Prop :=
  ∀ k, (∀ i ∈ Set.Icc 0 (M k), 0 ≤ c k i) ∧
    IntegrableOn (fun i => c k i ^ ((E.ε k - 1) / E.ε k)) (Set.Icc 0 (M k)) ∧
    IntegrableOn (fun i => p k i * c k i) (Set.Icc 0 (M k))

/-- **Profit of a firm.** The profit `π(k, i) = p(k, i) y(k, i) - ∑ l, ∫ p(l, j) x(k, i, l, j) dj -
w l(k, i) - w f k` of firm `i` of industry `k` in the allocation `A`.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, p. 7)][baqaee2016cascading],
the profit of a firm. -/
noncomputable def profit (M : Fin N → ℝ) (A : Allocation N) (k : Fin N) (i : ℝ) : ℝ :=
  A.price k i * A.output k i - inputCost M A.price A.wage (A.labor k i) (A.input k i) -
    A.wage * E.f k

/-- **Income of the household.** Its wage income for one unit of labor plus all profits, `w * 1 +
∑ k, ∫ i in [0, M k], π(k, i)`.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, p. 7)][baqaee2016cascading],
the household's budget, whose right side is the wage income `w l` with `l = 1` plus profits. -/
noncomputable def income (M : Fin N → ℝ) (A : Allocation N) : ℝ :=
  A.wage * 1 + ∑ k, ∫ i in Set.Icc 0 (M k), E.profit M A k i

/-- **General equilibrium.** `E.IsGeneralEquilibrium M z μ A` says that the allocation `A` is a
general equilibrium of the economy `E` for the masses `M`, the productivities `z` and the markup
function `μ`: for positive masses `M k` and productivities `z k`, with the wage the numeraire
`w = 1` and positive prices,

* every firm `(k, i)`, `i ∈ [0, M k]`, uses an admissible input plan and produces
  `y(k, i) = E.production M z k l(k, i) x(k, i)`;
* (i) each firm minimizes its cost given the demand it faces: no admissible input plan with at least
  the same output costs less (`inputCost`), and it prices at the markup over marginal cost,
  `p(k, i) y(k, i) = μ k * inputCost ...`, the cost per unit of a constant-returns technology being
  its marginal cost;
* (ii) the household's consumption is an admissible plan within its budget, `expenditure ≤ income`,
  that maximizes `E.utility` among all admissible plans within the budget;
* (iii) the government's budget balances: this has no content, since the source's household budget
  has no tax or transfer and its model gives the government no instrument (the paper never uses the
  words "tax" or "transfer"), so it is not stated; and
* (iv) goods markets clear, `y(k, i) = c(k, i) + ∑ l, ∫ j in [0, M l], x(l, j, k, i)`, and the labor
  market clears, `∑ k, ∫ i in [0, M k], (l(k, i) + f k) = 1`, labor in unit supply, with the
  integrals of profits, labor and demands existing.

A firm with output `0` has cost `0` (cost minimization) and so `p y = μ * cost` holds for any price:
the price of such a firm is free.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, Definition 2.2, pp. 8–9, and
the household's and firms' problems, pp. 6–8)][baqaee2016cascading]. The source calls its condition
(i) "deliberately vague" and leaves prices to a markup function; the formulation of (i) as cost
minimization and `p y = μ * cost` is this definition's reading of it, as are positive masses,
productivities and prices, the admissible plans and the integrability conditions. -/
structure IsGeneralEquilibrium (M z : Fin N → ℝ)
    (μ : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ) (A : Allocation N) : Prop where
  mass_pos : ∀ k, 0 < M k
  productivity_pos : ∀ k, 0 < z k
  wage_eq_one : A.wage = 1
  price_pos : ∀ k, ∀ i ∈ Set.Icc 0 (M k), 0 < A.price k i
  firm_plan : ∀ k, ∀ i ∈ Set.Icc 0 (M k), E.IsInputPlan M A.price (A.labor k i) (A.input k i)
  output_eq : ∀ k, ∀ i ∈ Set.Icc 0 (M k),
    A.output k i = E.production M z k (A.labor k i) (A.input k i)
  cost_min : ∀ k, ∀ i ∈ Set.Icc 0 (M k), ∀ (l' : ℝ) (x' : Fin N → ℝ → ℝ),
    E.IsInputPlan M A.price l' x' → A.output k i ≤ E.production M z k l' x' →
      inputCost M A.price A.wage (A.labor k i) (A.input k i) ≤ inputCost M A.price A.wage l' x'
  markup_pricing : ∀ k, ∀ i ∈ Set.Icc 0 (M k),
    A.price k i * A.output k i =
      μ M z k * inputCost M A.price A.wage (A.labor k i) (A.input k i)
  household_plan : E.IsConsumptionPlan M A.price A.cons
  budget : expenditure M A.price A.cons ≤ E.income M A
  utility_max : ∀ c' : Fin N → ℝ → ℝ, E.IsConsumptionPlan M A.price c' →
    expenditure M A.price c' ≤ E.income M A → E.utility M c' ≤ E.utility M A.cons
  profit_integrable : ∀ k, IntegrableOn (E.profit M A k) (Set.Icc 0 (M k))
  labor_integrable : ∀ k, IntegrableOn (A.labor k) (Set.Icc 0 (M k))
  demand_integrable : ∀ k, ∀ i ∈ Set.Icc 0 (M k), ∀ l,
    IntegrableOn (fun j => A.input l j k i) (Set.Icc 0 (M l))
  goods_clear : ∀ k, ∀ i ∈ Set.Icc 0 (M k),
    A.output k i = A.cons k i + ∑ l, ∫ j in Set.Icc 0 (M l), A.input l j k i
  labor_clear : ∑ k, ∫ i in Set.Icc 0 (M k), (A.labor k i + E.f k) = 1

/-- **The entries of the matrix `M̃`.** The diagonal matrix `M̃` has the entries
`massTilde M k = M k ^ ((1 - φ k * ε k) / (ε k - 1))` for the masses `M`.

Source: [D. Baqaee, *Cascading failures in production networks* (§2, Notation,
p. 8)][baqaee2016cascading]. -/
noncomputable def massTilde (M : Fin N → ℝ) (k : Fin N) : ℝ :=
  M k ^ ((1 - E.φ k * E.ε k) / (E.ε k - 1))

/-- The matrix `I - M̃ ^ (σ - 1) μ ^ (-σ) Ω` whose inverse defines the supplier centrality, where
`M̃` and `μ` are the diagonal matrices of `massTilde M` and the markups `μ` and the powers are
entrywise.

Source: [D. Baqaee, *Cascading failures in production networks* (§3, Definition 3.1,
p. 10)][baqaee2016cascading]. -/
noncomputable def supplierMatrix (M μ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.diagonal (fun k => E.massTilde M k ^ (E.σ - 1)) *
    Matrix.diagonal (fun k => μ k ^ (-E.σ)) * E.Ω

/-- **Supplier centrality.** The vector `β̃`, with `β̃ᵀ = βᵀ (I - M̃ ^ (σ - 1) μ ^ (-σ) Ω)⁻¹`, for
the masses `M` and markups `μ`; the powers are entrywise on the diagonal matrices. It is the
defining formula only when the inverse exists, as the source assumes, and has the junk value of
`Matrix.inv` otherwise (`supplierCentrality_spec`).

Source: [D. Baqaee, *Cascading failures in production networks* (§3, Definition 3.1,
p. 10)][baqaee2016cascading]. -/
noncomputable def supplierCentrality (M μ : Fin N → ℝ) : Fin N → ℝ :=
  E.β ᵥ* (E.supplierMatrix M μ)⁻¹

/-- The matrix `I - μ ^ (1 - σ) M̃ ^ (σ - 1) Ω` whose inverse defines the consumer centrality.

Source: [D. Baqaee, *Cascading failures in production networks* (§3, Definition 3.2,
p. 11)][baqaee2016cascading]. -/
noncomputable def consumerMatrix (M μ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.diagonal (fun k => μ k ^ (1 - E.σ)) *
    Matrix.diagonal (fun k => E.massTilde M k ^ (E.σ - 1)) * E.Ω

/-- **Consumer centrality.** The vector `α̃ = (I - μ ^ (1 - σ) M̃ ^ (σ - 1) Ω)⁻¹ μ ^ (1 - σ)
M̃ ^ (σ - 1) (α ∘ z ^ (σ - 1))`, for the masses `M`, markups `μ` and productivities `z`, where
`∘` is the entrywise product. It is the defining formula only when the inverse exists, as the
source assumes, and has the junk value of `Matrix.inv` otherwise (`consumerCentrality_spec`).

Source: [D. Baqaee, *Cascading failures in production networks* (§3, Definition 3.2,
p. 11)][baqaee2016cascading]. -/
noncomputable def consumerCentrality (M μ z : Fin N → ℝ) : Fin N → ℝ :=
  ((E.consumerMatrix M μ)⁻¹ *
    (Matrix.diagonal (fun k => μ k ^ (1 - E.σ)) *
      Matrix.diagonal (fun k => E.massTilde M k ^ (E.σ - 1)))) *ᵥ
        fun k => E.α k * z k ^ (E.σ - 1)

/-- **The supplier centrality solves its defining equation.** If the matrix
`I - M̃ ^ (σ - 1) μ ^ (-σ) Ω` is invertible, as the source assumes, then
`β̃ᵀ (I - M̃ ^ (σ - 1) μ ^ (-σ) Ω) = βᵀ`.

Source: derived here from the definition; [D. Baqaee, *Cascading failures in production networks*
(§3, Definition 3.1, p. 10)][baqaee2016cascading] defines `β̃` by the inverse. -/
theorem supplierCentrality_spec {M μ : Fin N → ℝ} (h : IsUnit (E.supplierMatrix M μ).det) :
    E.supplierCentrality M μ ᵥ* E.supplierMatrix M μ = E.β := by
  unfold supplierCentrality
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h, Matrix.vecMul_one]

/-- **The consumer centrality solves its defining equation.** If the matrix
`I - μ ^ (1 - σ) M̃ ^ (σ - 1) Ω` is invertible, as the source assumes, then
`(I - μ ^ (1 - σ) M̃ ^ (σ - 1) Ω) α̃ = μ ^ (1 - σ) M̃ ^ (σ - 1) (α ∘ z ^ (σ - 1))`.

Source: derived here from the definition; [D. Baqaee, *Cascading failures in production networks*
(§3, Definition 3.2, p. 11)][baqaee2016cascading] defines `α̃` by the inverse. -/
theorem consumerCentrality_spec {M μ z : Fin N → ℝ} (h : IsUnit (E.consumerMatrix M μ).det) :
    E.consumerMatrix M μ *ᵥ E.consumerCentrality M μ z =
      (Matrix.diagonal (fun k => μ k ^ (1 - E.σ)) *
        Matrix.diagonal (fun k => E.massTilde M k ^ (E.σ - 1))) *ᵥ
          fun k => E.α k * z k ^ (E.σ - 1) := by
  unfold consumerCentrality
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

end Economy

end Domains.Economics.InputOutput.LoveOfVarietyEconomy
