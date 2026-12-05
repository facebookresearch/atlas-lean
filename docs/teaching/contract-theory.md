# Contract Theory: a 14-week graduate course guide

A wage can depend on a project's outcome without revealing how hard anyone worked. This course asks what a principal can induce, how much it costs, and when a simple commission does as well as a general contract. In the capstone, changing a weak inequality to a strict one changes which profits are attainable.

**Entry requirements.** Finite probability, expected utility, constrained optimization, and elementary game theory. For the algorithmic unit, students should be able to distinguish an explicitly listed action set from one specified by a rule or oracle. The [proof and prerequisite index](contract-theory-proofs.md) links each week to its declarations and worked cases. Atlas's existing [two-type screening](../../blueprint/roadmap/GameTheory/mechanism-design/screening-with-two-types/README.md) and [combinatorial agency](../../blueprint/roadmap/GameTheory/mechanism-design/contracts-and-rational-cryptography/README.md) roadmap entries give broader context; a roadmap statement is not a substitute for an importable theorem.

Research-only material is collected in the sibling page [Contract theory frontier](contract-theory-frontier.md). Nothing on that page is a course theorem.

The one-import capstone client is [`examples/ContractTheoryCapstone.lean`](examples/ContractTheoryCapstone.lean). It imports `DomainsTest.Economics.HiddenAction` to check the project's bonus thresholds and profits. Its last example proves a separate fact for any hidden-action model with finitely many outcomes: actions with identical laws and costs have equivalent best-response and principal-favorable selection conditions. The client defines no substitute model or tie rule. The separate [additional exercise client](examples/ContractTheoryExtensions.lean) checks eleven solutions, including the fair-coin implementation threshold and a counterexample showing why one equal-cost rival does not settle weak implementation.

**Grading.** Each numbered weekly exercise is worth 5 points: 2 for setting up the model or inequality, 2 for the calculation, proof or counterexample, and 1 for interpreting the result under the stated assumptions. For the capstone, a correct profit without the action-selection condition misses the interpretation point. The two research-seminar exercises use their own 10-point scales.

Solution files, relative to the repository root:

- [`DomainsTest/Economics/ContractPreferences.lean`](../../DomainsTest/Economics/ContractPreferences.lean): Weeks 1–2
- [`DomainsTest/Economics/HiddenAction.lean`](../../DomainsTest/Economics/HiddenAction.lean): Weeks 2–4 and 8
- [`DomainsTest/Economics/ImplementableAction.lean`](../../DomainsTest/Economics/ImplementableAction.lean): Week 5
- [`DomainsTest/Economics/MinimumAgencyPayment.lean`](../../DomainsTest/Economics/MinimumAgencyPayment.lean): Week 6
- [`DomainsTest/Economics/BinaryContracts.lean`](../../DomainsTest/Economics/BinaryContracts.lean): Week 7
- [`DomainsTest/Economics/ScreeningOptimality.lean`](../../DomainsTest/Economics/ScreeningOptimality.lean): Weeks 9–11
- [`DomainsTest/Economics/AdditiveContracts.lean`](../../DomainsTest/Economics/AdditiveContracts.lean): Weeks 12–13
- [Unrestricted-wage exercise](../../DomainsTest/Economics/OptimalAdditiveContract.lean): Week 13
- [`DomainsTest/Economics/TeamContracts.lean`](../../DomainsTest/Economics/TeamContracts.lean): Week 14

## Conventions

- **Hidden action.** `Domains.Economics.HiddenAction.Model A O` has four fields:
  - `law : A → StdSimplex ℝ O`, written q_a;
  - `cost : A → ℝ`, written c_a;
  - `cost_nonneg`;
  - `reward : O → ℝ`, written r.
- **Quantities for a wage w : O → ℝ** (paid *to* the agent):
  - `payment w a` = P(w,a) = Σ_o q_a(o)w(o);
  - `agentUtility w a` = P(w,a) − c_a;
  - `profit w a` = R_a − P(w,a), where R_a = P(r,a) is the expected reward;
  - surplus S_a = R_a − c_a.
- **Predicates:**
  - `LimitedLiability w`: w(o) ≥ 0 for every outcome o, including outcomes that occur with probability zero.
  - `Participates ū w a`: ū ≤ agentUtility.
  - `BestResponse w a`: weak incentive compatibility.
  - `Selected w a`: a best response whose profit is maximal among all best responses. This is the principal-favorable selection.
  - `StrictlyImplements w a`: every other action is strictly worse for the agent.
- **Standing assumptions.** The principal is risk neutral. Commitment on observable outcomes is enforceable. No wage is paid for effort itself.
- **Lotteries** are `StdSimplex ℝ O`, never unconstrained weights. Expected value is `MathlibExt.Economics.ExpectedUtility.expectedUtility`.
- **Screening** uses `MathlibExt.Economics.Screening`. There the payment flows *from* the buyer.

### Weak versus strict

1. `BestResponse` (≥) is weaker than `StrictlyImplements` (>). Only strict implementation pins down a unique best response.
2. A weakly IC target can fail to be `Selected`: the principal prefers a tied rival. Never assume that a weakly IC target wins an exogenous tie.
3. Weak acceptance: the observable-effort contract leaves the agent exactly at the outside option.
4. A rival lottery with the same outcome law and cost rules out strict implementation: its average utility equals the target's under every wage. It does not settle weak implementation. For that, **no** matching rival lottery may be cheaper (Week 5).
5. Threshold rules use ≥. An action at its threshold can be dropped without hurting the agent, so best replies need not be unique.
6. A favorable equilibrium can exist even when no contract guarantees work in every equilibrium.

### Input cost model

- **Explicit hidden-action instance.** The input is n actions and m outcomes: n·m probabilities, n costs and m rewards, all exact rationals.
  - The minimum-payment program for one target has m nonnegative variables and n − 1 IC rows.
  - To enforce a specified outside option, add the participation row. At outside option zero, it is redundant if some action costs zero (Week 6).
  - One program is solved per action.
- **Additive bundle instance.** The input is n pairs (weight, cost) of exact rationals.
  - It is not a table of the 2^n bundle values.
  - It is not a demand oracle or a value oracle.
- **The exact search** scores at most n + 1 candidate shares. Scoring each candidate examines n items, so the scoring step uses at most n(n + 1) item evaluations.
- **What the bound is not.** It excludes constructing the candidate list and comparing the scores. It is not a word-level or bit-level runtime claim, and it says nothing about searching all subsets.
- Oracle models and hardness beyond additivity are frontier material.

---

## Week 1: Preferences and lotteries

**Objective.** Compute expected values over finite lotteries, use linearity in mixtures, and see that weights on unreachable outcomes do not count.

**Declarations.** In `MathlibExt.Economics.ExpectedUtility`:
- `IsPreferenceRelation`
- `expectedUtility`
- `expectedUtility_single`
- `expectedUtility_mix`

Module: `Domains.Economics.ExpectedUtility.VonNeumannMorgenstern`.

**Lesson.**
- **Definition.** EU(p,u) = Σ_o p(o)u(o) for p ∈ Δ(O).
- **Theorem (linearity).** For λ ∈ [0,1], EU(λp + (1−λ)p′) = λ·EU(p) + (1−λ)·EU(p′).
- **Degenerate lottery.** EU(δ_o) = u(o).
- **Support.** If p(o) = 0, the value u(o) does not enter EU(p,u).
- **Why the simplex matters.** With unconstrained weights such as (2, −1), nonnegative wages can have negative "expectation". The simplex rules this out.

**Exercises.** The prize pays 0 in state 0 and 4 in state 1.

1. *(Compute.)* Put weight α on δ₀ and 1 − α on δ₁. Find the expected prize.
   *Solution.* By linearity and the degenerate-lottery rule, α·0 + (1−α)·4 = (1−α)·4. For example, α = ½ gives 2.
   *Checked:* `mix_value`.

2. *(Prove.)* Show that the endpoints α = 1 and α = 0 give 0 and 4.
   *Solution.* Substitute into (1−α)·4. At α = 1 the mixture is δ₀ itself, and `expectedUtility_single` gives the prize at state 0, which is 0.

3. *(Break the intuition that promises raise value.)* Let utility u be arbitrary, and let the wage pay an arbitrarily large amount L in state 1 under the law δ₀. Find EU.
   *Solution.* EU = u(0), whatever L is. A large wage on an unreachable outcome has no effect on expected value.
   *Checked:* `off_path_prize`.

Solutions: [`ContractPreferences.lean`](../../DomainsTest/Economics/ContractPreferences.lean).

---

## Week 2: Risk allocation

**Objective.** Compare a sure amount with an equal-mean lottery. Construct the certainty equivalent. See that risk-neutral incentive thresholds do not survive risk aversion.

**Declarations.**
- In `MathlibExt.Economics.Risk`: `insuredWealth_self`, `expectedUtility_insuredWealth_le_full`, `IsCertaintyEquivalent.unique`, `existsUnique_isCertaintyEquivalent`.
- From Mathlib: `ConcaveOn.le_map_sum`.
- Modules: `Domains.Economics.Risk.CertaintyEquivalent`, `Domains.Economics.Risk.FairInsurance`.

**Lesson.**
- **Theorem (finite Jensen).** Let u be concave on a convex wealth domain, and let a lottery have finite normalized weights and values in that domain. Then Σ p_i u(x_i) ≤ u(Σ p_i x_i).
- **Actuarially fair full insurance.** With concave utility and complete access to fairly priced indemnities whose resulting wealth is in the utility domain, full insurance replaces wealth by its mean in every state. It weakly dominates any such indemnity, including no insurance.
- **Theorem (certainty equivalent).** Let u be continuous and strictly increasing on a closed bounded interval I = [a,b] that contains the lottery's values. Then there is exactly one c ∈ I with u(c) = EU.
  - Existence uses the intermediate value theorem.
  - Uniqueness uses strict monotonicity.
- **Square root.** It is strictly increasing and strictly concave on [0, ∞) (`sqrt_preferences`).

**Exercises.** The fair draw puts probability ½ on each of the states 0 and 4.

1. *(Compute.)* Find the mean, the square-root expected utility, the certainty equivalent on [0,4], and compare with the sure amount 2.
   *Solution.*
   - Mean: 2.
   - EU = ½·0 + ½·√4 = 1.
   - The CE is 1, because √1 = 1, and it is the only CE in [0,4].
   - Since 1 < √2, the agent strictly prefers the sure 2.
   - A risk-neutral agent is indifferent between the draw and the sure 2. That indifference disappears under √.
   *Checked:* `ContractPreferences.certainty_equivalent`, `HiddenAction.insurance_problem`.

2. *(Prove.)* Initial wealth is 5, and the loss equals the prize. Show that the actuarially fair premium for full cover is 2, that full cover leaves 3 in both states, and that it weakly dominates no cover under √.
   *Solution.*
   - The fair premium is the expected loss, which is 2.
   - Insured wealth is 5 − 4 + 4 − 2 = 3 in the loss state and 5 − 2 = 3 otherwise. This is `insuredWealth_self`.
   - Jensen (`expectedUtility_insuredWealth_le_full`) gives E[√(uninsured wealth)] ≤ √3, since the uninsured wealth values 5 and 1 lie in [0, ∞).
   *Checked:* `full_cover`.

3. *(Break risk neutrality.)* Use the Week 8 project with wage 0 on failure and 2 on success. The agent's Bernoulli utility is √ of the wage, and effort cost is additive. Show that high effort is no longer a best response.
   *Solution.*
   - High effort gives ¾√2 − 1.
   - Low effort gives ¼√2.
   - The difference is √2/2 − 1 < 0, because √2 < 2.
   *Checked:* `risk_averse_reversal`.

Solutions: [`ContractPreferences.lean`](../../DomainsTest/Economics/ContractPreferences.lean), [`HiddenAction.lean`](../../DomainsTest/Economics/HiddenAction.lean).

---

## Week 3: Commitment, transfers, outside option, observability

**Objective.** Set up the hidden-action model. Bound profit by surplus net of the outside option. Attain the bound when effort is observable. Separate a zero outside option from a positive one.

**Declarations.** In `Domains.Economics.HiddenAction.Model`:
- `profit_add_agentUtility`
- `profit_le_observable`
- `payment_const`
- `observable_attains`
- `payment_nonneg`
- `participates_of_zero_cost`

**Lesson.**
- **Theorem 3.1 (surplus identity).** profit + agentUtility = S_a for every wage.
- **Theorem 3.2.** If `Participates ū w a`, then profit ≤ S_a − ū.
- **Theorem 3.3 (observable effort).** Assume ū ≥ 0. The constant wage c_a + ū satisfies limited liability, gives the agent exactly ū (weak acceptance), and earns S_a − ū.
  - This is a contract that *requires* a. It makes no hidden-action incentive claim.
- **Theorem 3.4.** Suppose limited liability holds and some action z has cost 0. Then every best response a satisfies agentUtility(a) ≥ agentUtility(z) = P(w,z) ≥ 0, so participation at ū = 0 is automatic.
  - At ū > 0 participation must be imposed separately.

**Exercises.** Use the Week 8 project.

1. *(Compute.)* Find the profit from requiring high effort at the sure wage 1, and decide whether that wage makes high effort a best response under hidden action.
   *Solution.*
   - Under the sure wage 1, agentUtility(high) = 1 − 1 = 0 ≥ 0, so high effort participates.
   - profit(high) = 3 − 1 = 2 = S_high.
   - Low effort gives the agent 1 > 0, so high effort is *not* a best response once effort is hidden.
   *Checked:* `observable_high`.

2. *(Prove.)* Prove Theorem 3.4, and apply it to the wage 0 on failure and 2 on success.
   *Solution.*
   - The general argument is above (`participates_of_zero_cost`).
   - Applied here: the low action is free, and both best responses earn ½ ≥ 0 (Week 8, `boundary`).

3. *(Break each hypothesis.)*
   (a) With the zero wage and ū = 1, check participation.
   (b) Without limited liability, use the constant wage −1.
   *Solution.*
   - (a) The low action is a best response with utility 0 < 1, so participation fails (`high_reservation_refusal`).
   - (b) The low action is a best response with utility −1 < 0, so participation fails even at ū = 0 (`negative_wage_refusal`).

Solutions: [`HiddenAction.lean`](../../DomainsTest/Economics/HiddenAction.lean).

---

## Week 4: Endogenous choice

**Objective.** Prove that best responses and favorable selections exist, separate strict from weak incentive compatibility, and use revealed preference over outcome-only contracts.

**Declarations.** In `Domains.Economics.HiddenAction.Model`:
- `exists_selected`
- `eq_of_strict_of_bestResponse`
- `selected_of_strict`
- `bestResponse_iff`
- `revealed_payment_difference`

Source: Dütting, Feldman and Talgam-Cohen, [*Algorithmic Contract Theory: A Survey*](https://arxiv.org/abs/2412.16384v1), §2, where the agent's tie among best responses is broken first in the principal's favor.

**Lesson.**
- **Theorem 4.1.** Let A be finite and nonempty. Then every wage has a selected action: maximize the agent's utility, then maximize profit over the finite set of best responses. Existence is proved, not stored as a field.
- **Theorem 4.2.** Strict implementation makes the target the only best response, so it is selected under every tie rule.
- **Theorem 4.3 (`bestResponse_iff`).** a is a best response iff c_a − c_j ≤ P(w,a) − P(w,j) for every j.
- **Theorem 4.4 (revealed payment difference).** Suppose a is a best response to w and b is a best response to v. Then P(w,b) − P(v,b) ≤ P(w,a) − P(v,a). No effort observation, uniqueness, or tie rule is assumed.

**Exercises.** Use the Week 8 project unless stated otherwise.

1. *(Compute.)* For a general wage (w₀, w₁), find both expected payments, and characterize when high effort is a best response.
   *Solution.*
   - P(w, low) = ¾w₀ + ¼w₁.
   - P(w, high) = ¼w₀ + ¾w₁.
   - High is a best response iff 2 ≤ w₁ − w₀.
   *Checked:* `payments`, `high_weak_iff_spread`.

2. *(Prove.)* Take w paying 0 and 2 (eliciting high) and v = 0 (eliciting low). Verify Theorem 4.4.
   *Solution.* P(w, low) − P(v, low) = ½ − 0 ≤ P(w, high) − P(v, high) = 3/2 − 0.

   Then use Theorem 4.3 for actions x and y with the same law:
   - P(w,x) = P(w,y) for every w, so x is a best response only if c_x ≤ c_y.
   - With c_x < c_y, the action y is never a best response (`exercise04_sameLaw_higherCost_not_bestResponse` in the extensions client).
   - With equal costs, x and y have equal agent utility and equal profit under every wage. So x is a best response iff y is, and x is selected iff y is: both or neither. A third action can still beat both, as can another tied best response with higher profit.
   - If x and y are the only actions, both are always selected. Then the selected action is not unique, but the selected profit is determined.

3. *(Break: weak IC does not mean selected.)*
   (a) At wage (0, 2), is low effort a best response, and is it selected?
   (b) At wage 0, can high effort be selected?
   *Solution.*
   - (a) Low is a best response with utility ½, but its profit ½ < 3/2, so it is not selected (`favorable_boundary`).
   - (b) No. High would earn the principal more, but it is not a best response, hence not selected (`not_selected_at_zero`).

Solutions: [`HiddenAction.lean`](../../DomainsTest/Economics/HiddenAction.lean). The equal-law equivalence and the two-schedule revealed-preference example are checked in [`examples/ContractTheoryCapstone.lean`](examples/ContractTheoryCapstone.lean).

---

## Week 5: Implementability

**Objective.** Characterize the targets that some nonnegative wage makes a best response.

**Declarations.** In `Domains.Economics.HiddenAction.Model` (module `Domains.Economics.ImplementableAction`):
- `WeaklyImplementable a`: some limited-liability wage makes a a best response.
- `HasCheaperRivalMixture a`: some lottery over the rivals of a, that is, over actions other than a, reproduces a's entire outcome law at strictly lower expected cost.
- `weaklyImplementable_iff_no_cheaperRivalMixture`.

The proof uses the repository's linear-programming duality, a Farkas alternative.

**Sources.**
- Dütting, Roughgarden and Talgam-Cohen, [*Simple versus Optimal Contracts*](https://arxiv.org/abs/1808.03713v3), Appendix A.2, Proposition 2.
- Dütting, Feldman and Talgam-Cohen, [*Algorithmic Contract Theory: A Survey*](https://arxiv.org/abs/2412.16384v1), §3.2, Proposition 3.5.

**Theorem 5.1.** Over finite actions and outcomes, `WeaklyImplementable a` ↔ ¬`HasCheaperRivalMixture a`.

*Proof.*

(⇒) Suppose the rival lottery λ matches q_a at lower cost, and w is any wage. Then

Σλ_j·agentUtility(w, j) = P(w,a) − Σλ_j c_j > agentUtility(w, a),

so some rival strictly beats a.

(⇐) Weak implementability is the system w ≥ 0, Mw ≤ b, where
- the rows of M are q_j − q_a;
- b_j = c_j − c_a.

If the system is infeasible, Farkas gives y ≥ 0 with yᵀM ≥ 0 and yᵀb < 0. Each row of M sums to zero, so the nonnegative vector yᵀM sums to zero, hence yᵀM = 0. Since y ≠ 0, normalizing y gives a cheaper rival mixture. ∎

**Remarks.**
- The statement concerns weak incentives only. It says nothing about who wins a tie or about participation at a given outside option.
- Adding a constant to w changes no utility difference, so limited liability does not change implementability. It does change the payment.

**Exercises.**

*Setting.* Binary outcomes (failure, success).
- Target 0 tosses a fair coin, at cost c.
- Rival 1 fails surely, at cost 0.
- Rival 2 succeeds surely, at cost 1.

No single rival has the target's law.

1. *(Compute.)* For which c is the target weakly implementable?
   *Solution.*
   - The fifty-fifty lottery over rivals 1 and 2 matches the target's law at cost ½.
   - On the rivals, cost equals success probability, so every matching lottery costs exactly ½.
   - Write d = w(success) − w(failure). The target gives the agent at least the utility of rival 1 iff d/2 ≥ c, and at least the utility of rival 2 iff d/2 ≤ 1 − c. Weak implementation requires both inequalities and allows equality in either.
   - Both hold for some d iff c ≤ ½.

2. *(Boundary: equal cost is no obstruction.)* Take c = ½.
   *Solution.*
   - The matching lottery ties the target's cost, and the target is weakly implementable (`equalCost_rivalMixture`).
   - The wage (0, 1) is nonnegative, and all three actions tie at utility 0 (`equalCost_wage`).
   - The target is a best response but is not strictly implemented. Here weak implementation works because *every* matching lottery costs ½, not just because one does.
   - For a counterexample, let three actions have the same observable outcome and costs 1, 1, and 0. The second exactly matches the first in law and cost, yet the third beats the first under every wage. The [checked example](examples/ContractTheoryExtensions.lean) is `exercise05_equalCost_match_not_sufficient`.

3. *(Break: a genuinely mixed obstruction.)* Take c = 1.
   *Solution.*
   - Both rivals get positive weight in the lottery, which matches the law at cost ½ < 1.
   - No single rival has the target's law, and the target is not weakly implementable (`genuinelyMixed_obstruction`).
   - *Contrast:* in a one-action model there are no rivals, so the only action is weakly implementable however costly it is (`soleAction_weaklyImplementable`).

Solutions: [`ImplementableAction.lean`](../../DomainsTest/Economics/ImplementableAction.lean).

---

## Week 6: Minimum expected payment

**Objective.** Write the minimum-payment program exactly, prove that its optimum exists, and assemble an optimal contract that respects favorable ties.

**Declarations.** In `Domains.Economics.HiddenAction.Model` (module `Domains.Economics.MinimumAgencyPayment`):
- `minPayMatrix`, `minPayBound`, `minPayObjective`
- `minPayObjective_dotProduct`, `minPayMatrix_mulVec`, `minPay_feasible_iff`
- `minPayIRMatrix`, `minPayIRBound`, `minPayIR_feasible_iff`
- `IsMinPay`, `exists_minPay`, `exists_minPay_of_zero_cost`
- `exists_optimal_contract_of_zero_cost`, `exists_optimal_contract`

**Sources.**
- [*Simple versus Optimal Contracts*](https://arxiv.org/abs/1808.03713v3), Appendix A, LP (11).
- [The survey](https://arxiv.org/abs/2412.16384v1), Proposition 3.1, Figure 3 and Remark 3.2.

**Lesson.**
- **Program for target a, in max convention.**
  - Variables: outcome wages w ≥ 0. They are not payments indexed by the hidden action.
  - Rows, one per rival j ≠ a: (q_j − q_a)·w ≤ c_j − c_a.
  - Objective: maximize −q_a·w.
- **Theorem 6.1.** The objective equals −P(w,a) (`minPayObjective_dotProduct`), and feasibility is exactly limited liability plus weak best response (`minPay_feasible_iff`).
- **Participation row.** −q_a·w ≤ −(ū + c_a). It enforces weak participation at any real ū (`minPayIR_feasible_iff`).
  - It can be dropped when ū = 0 and some action costs nothing.
- **Theorem 6.2.** On a finite action set, every feasible program attains its minimum (`exists_minPay`, `exists_minPay_of_zero_cost`).
  - Limited liability bounds the payment below by 0, even when the feasible wages are unbounded.
  - No optimizer is assumed and no bounded-wage hypothesis is used.
- **Theorem 6.3.** Solve one program per feasible target, then maximize profit over the solutions. The winning pair is jointly optimal, and its action is `Selected` at its wage (`exists_optimal_contract_of_zero_cost`; `exists_optimal_contract` for any real ū on a nonempty action set).
  - Suppose a tied best response j earned more.
  - The wage is feasible for j's program, so j's profit is at most j's own optimum, which is at most the winner's. Contradiction.

In the Week 8 project, the global upper bound is 3/2 (`optimal_hidden`). At (0, 2), high and low are both best responses. High attains the bound under principal-favorable selection; low yields only 1/2.

**Exercises.**

*Setting.* Each action reveals itself in the outcome.
- Low costs 0; high costs 1.
- The reward is 4 on the high outcome and 0 otherwise.
- High is a best response iff w(high) ≥ w(low) + 1.

1. *(Compute the rows.)* Evaluate the high program's rival row and objective at the wage (0, 2).
   *Solution.*
   - The row is (q_low − q_high)·w = 0 − 2 = −2, and the bound is c_low − c_high = −1, so the row holds.
   - The objective is −2.
   - The cheapest wage is (0, 1), with payment 1 (`IsMinPay 0`).
   - At (0, 1) both actions are best responses, but only high is selected.
   - The global optimum earns 4 − 1 = 3 (`exists_optimal_contract_of_zero_cost`).

2. *(Two refuters.)*
   (a) Show that feasibility does not imply minimality.
   (b) Replace the technology by one where both actions have the same law.
   *Solution.*
   - (a) The wage (0, 2) is feasible but not a minimum-payment wage, since (0, 1) pays less.
   - (b) The costly target's rival row reads 0 ≤ −1, so no wage is feasible.

3. *(Participation row.)* Take ū = 1.
   *Solution.*
   - The IC-only optimum (0, 1) violates the participation row, since its utility is 1 − 1 = 0 < 1.
   - With the row included, the minimum payment is 2, at the wage (0, 2).

Solutions: [`MinimumAgencyPayment.lean`](../../DomainsTest/Economics/MinimumAgencyPayment.lean).

---

## Week 7: Linear versus unrestricted contracts

**Objective.** Show that a bounded linear share is optimal with binary outcomes, and see two different ways this fails with three outcomes.

**Declarations.** In `Domains.Economics.BinaryContracts`:
- `linearWage`, `limitedLiability_linearWage`, `payment_linearWage`, `payment_fin_two`
- `exists_linear_dominating`, `exists_optimal_bounded_share`, `exists_optimal_linear_contract`
- `signalModel`, `signalBonus`, `signal_linear_profit_le`, `signal_profit_gap`, `signal_profit_le`

**Sources.**
- Dütting, Ezra, Feldman and Kesselheim, [*Combinatorial Contracts*](https://arxiv.org/abs/2109.14260v2), Observation 2.1 and its Appendix A proof.
- [The survey](https://arxiv.org/abs/2412.16384v1), Proposition 3.9.

**Theorem 7.1 (binary dominance).**

*Setting.*
- Outcomes 0 and 1 with rewards 0 and r ≥ 0.
- A finite action set.
- A limited-liability wage w.
- Any *weak* best response a to w. The given response need not win its tie.

*Claim.* There are a share α ∈ [0,1] and an action b, `Selected` under the linear wage αr, such that profit(w, a) ≤ profit(αr, b).

No zero-cost action is needed.

*Proof sketch.* Write P(w,a) = w₀ + f(a)(w₁ − w₀), where f(a) is the success probability.
- **Spread in [0, r], r > 0.** Take α = (w₁ − w₀)/r.
  - Every utility falls by w₀ and every profit rises by w₀.
  - So best responses and favorable selection are unchanged, and profit rises by w₀ ≥ 0.
  - Equal wages are the case α = 0.
- **Failure-heavy (w₁ < w₀).** Take α = 0. A response b₀ selected at zero wage has minimal cost.
  - Comparing a with b₀ under w gives (w₀ − w₁)(f(b₀) − f(a)) ≥ c(a) − c(b₀) ≥ 0, so f(b₀) ≥ f(a).
  - Hence r·f(b₀) ≥ r·f(a) − P(w,a).
- **Zero success reward or excessive spread.** If r = 0 then every nonnegative wage yields profit at most zero, and the zero wage attains zero. If r > 0 and the spread exceeds r, profit under w is also at most zero, whereas the zero wage yields nonnegative profit.

**Theorem 7.2.** On a finite nonempty action set, there exist a share α* in [0,1] and a principal-favored best response b* at α* such that profit(α,a) ≤ profit(α*,b*) for every share α in [0,1] and every weak best response a to α. This holds for any finite outcome space and is proved by compactness (`exists_optimal_bounded_share`). With binary outcomes, Theorem 7.1 makes that share optimal among *all* limited-liability contracts (`exists_optimal_linear_contract`).

**Exercises.** Use the Week 8 project (r = 4) unless stated otherwise. Wages are written (failure, success).

1. *(Compute dominance.)*
   *Solution.*
   - **Failure-heavy (1, 0).** Low is selected with profit 1 − ¾ = ¼. Zero wage selects low with profit 1.
   - **(1, 3), spread exactly 2.** Low and high tie, and low is a weak best response, but favorable selection picks high, with profit 3 − 5/2 = ½. With the high action selected, the share ½ earns 3/2; choosing low at the same tie earns only ½.
   - **Spread 5 > r: (0, 5).** High is selected and loses money: 3 − 15/4 = −¾.
   - **Equal wages (1, 1) with equal costs 0 and 0.** Low is a weak best response but not selected.
   - **Zero reward, r = 0.** The flat wage (1, 1) earns −1 with low, below the profit 0 of the share 0.

2. *(An implementability gap.)*
   *Setting.* Rewards 0, 1, 2.
   - Action 0: reward 0 surely, cost 0.
   - Target, action 1: reward 1 w.p. ½, else 0, cost ¼.
   - Rival, action 2: reward 2 w.p. ¼, else 0, cost 0.
   Target and rival have the same mean, ½.
   *Solution.*
   - Under the linear wage αr the target gets α/2 − ¼, which is below the rival's α/2 for every real α. No linear wage makes the target even weakly IC.
   - The wage (0, ¾, 0) gives the target ¾·½ − ¼ = ⅛ > 0 and every other action 0, so the target is strictly implemented.
   - This shows only that the target is not implementable by a linear wage. The next exercise exhibits a strict profit gap.

3. *(A strict profit gap with equal rewards on different signals.)*
   *Setting* (`signalModel`). Rewards (0, 1, 1).
   - The free action gives outcome 0 or outcome 2 with probability ½ each.
   - The costly action, cost ¼, gives outcome 1 surely.
   *Solution.*
   - **`signalBonus`** pays ¼ on outcome 1 only. Both actions tie at utility 0, and the costly action is selected with profit 1 − ¼ = ¾.
   - **Shares.** The free action earns (1 − α)/2 ≤ ½. The costly action is a best response only when α ≥ ½, and then earns 1 − α ≤ ½.
   - So every share earns at most ½ at any weak best response (`signal_linear_profit_le`, `signal_profit_gap`). The share 0 attains ½.
   - Nothing beats ¾ among limited-liability wages (`signal_profit_le`).
   - Without favorable tie-breaking, the bonus ⅜ makes the costly action strict, with profit ⅝ > ½.

Solutions: [`BinaryContracts.lean`](../../DomainsTest/Economics/BinaryContracts.lean).

---

## Week 8: Capstone on the general model

**Objective.** Run Weeks 3–7 on one `HiddenAction.Model`, not on scalar aliases.

**Instance** `DomainsTest.Economics.HiddenAction.project`:
- Actions: `false` = low, `true` = high.
- Laws: low (¾, ¼), high (¼, ¾), over (failure, success).
- Costs 0 and 1; rewards 0 and 4; so R_low = 1 and R_high = 3.
- `bonus b` pays 0 on failure and b on success.

**General derivation first.** Let 0 ≤ p_L < p_H ≤ 1 be the success probabilities. Low effort costs zero, and high effort costs c ≥ 0. The coincident zero-cost boundary is included.
- A wage (w₀, w₁) makes high a best response iff w₁ − w₀ ≥ c/(p_H − p_L).
- Strict implementation needs strict inequality.
- Among limited-liability wages that **weakly** implement high effort, the minimum expected payment is p_H·c/(p_H − p_L), attained with w₀ = 0 and the threshold spread. Strict implementation needs a strictly larger spread; the weak minimum is then an infimum, not an attained minimum.

**Checks.**
- **Thresholds.** High is weakly IC iff b ≥ 2 (`high_weak_iff`) and strictly IC iff b > 2 (`high_strict_iff`).
- **b = 2.** Both actions are best responses with utility ½. Profits are ½ (low) and 3/2 (high) (`boundary`). High is selected and low is not (`favorable_boundary`).
- **b = 5/2.** High is strict and selected, with profit 9/8 (`strict_bonus`).
- **b = 0.** Low is strict with profit 1 (`zero_bonus`).
- **Observable effort.** A sure 1 earns 2, but does not make high a best response (`observable_high`).
- **Optimum.** No limited-liability contract, including one that pays on failure, earns more than 3/2 from any best response (`optimal_hidden`). The contract `bonus 2` attains 3/2 **if high effort is selected**. Low effort also satisfies weak IC and gives profit ½. At success bonuses just above two, high is strict and profit approaches 3/2 from below.

**Exercises.**

1. *(Compute.)* Reproduce every check above from `payments`.
   *Solution.*
   - At b = 2: low gets 2/4 = ½ and high gets 6/4 − 1 = ½. Profits are 1 − ½ and 3 − 3/2.
   - At b = 5/2: profit is 3 − 15/8 = 9/8.

2. *(Prove the optimum.)*
   *Solution.*
   - If low is a best response, profit ≤ 1 − (¾w₀ + ¼w₁) ≤ 1.
   - If high is a best response, then w₁ − w₀ ≥ 2, so profit = 3 − (w₀ + ¾(w₁ − w₀)) ≤ 3 − 3/2.
   - The agency cost relative to the first-best 2 is ½. It equals the agent's rent at `bonus 2`.

3. *(Comparative statics with a nonzero failure wage.)*
   (a) In the project, how does a failure wage of 1 change the required success wage?
   (b) In the inspection technology, find the threshold spread.
   *Inspection technology* (`inspection`): low gives failure surely; high gives (½, ½); costs 0 and 2; rewards 0 and 9.
   *Solution.*
   - (a) The spread must still be at least 2, so the success wage rises to 3. The wage (1, 3) works and (1, 2) does not (`positive_failure_wage`).
   - (b) The formula gives 2/(½ − 0) = 4. High is a best response iff w₁ − w₀ ≥ 4 (`inspection_threshold`).

Run the capstone with `lake build DomainsTest.Economics.HiddenAction`, then `lake env lean docs/teaching/examples/ContractTheoryCapstone.lean`.

---

## Week 9: Hidden types versus hidden actions

**Objective.** Move to screening and derive single-crossing consequences of incentive compatibility.

**Declarations.** In `MathlibExt.Economics.Screening`:
- `Menu`, `utility`, `IndividuallyRational`, `IncentiveCompatible`, from `Domains.Economics.Screening`.
- `utility_increasingDifferences_eq`, `utility_strictIncreasingDifferences`, `incentiveCompatible_iff_paymentDifference`, `qL_le_qH_of_incentiveCompatible`, `FeasibleMenu`, from `Domains.Economics.ScreeningOptimality`.

**Sources.**
- Bolton and Dewatripont, *Contract Theory* (MIT Press, 2005), §2.1, "The Simple Economics of Adverse Selection": conceptual reading.
- MIT 14.124 (Spring 2017), [*Lectures on the Theory of Contracts*, Lecture Notes 3](https://ocw.mit.edu/courses/14-124-microeconomic-theory-iv-spring-2017/8e0c2484aed6906405ffe7d9ba73375e_MIT14_124S17_LecNote3.pdf), §3, the model source.

**Lesson.**
- **Setting.** Type θ buying quality q at price t has utility θq − t. A menu lists (q_L, t_L) and (q_H, t_H).
- A report states a valuation, as a bid does in a private-values auction. It is not an observation of effort.
- **Theorem 9.1.** The difference of trade-up gains equals (θ_H − θ_L)(q_H − q_L). It is strictly positive when both differences are.
- **Theorem 9.2.** IC holds iff θ_L(q_H − q_L) ≤ t_H − t_L ≤ θ_H(q_H − q_L). No ordering is needed.
- **Theorem 9.3.** If θ_L < θ_H and IC holds, then q_L ≤ q_H.

**Exercises.** Menus are written (q_L, t_L, q_H, t_H).

1. *(Compute.)* Types 1 and 2, menu (1, 1, 3, 4). Find each type's trade-up gain.
   *Solution.*
   - Type 1: (3 − 4) − (1 − 1) = −1.
   - Type 2: (6 − 4) − (2 − 1) = 1.
   - Each type prefers its own contract, and the bounds 2 ≤ 3 ≤ 4 confirm IC.
   *Checked:* `exercise09_1_tradeUpGains`.

2. *(Prove that pooling is feasible.)* Types 1 and 2, menu (1, 1, 1, 1).
   *Solution.*
   - Utilities are 0 and 1, so both types participate.
   - The IC bounds read 0 ≤ 0 ≤ 0.
   - Strictly ordered types need not receive strictly ordered qualities.
   *Checked:* `exercise09_2_pooling`.

3. *(Break θ_L < θ_H.)* Menu (2, 2, 1, 1), with q_H < q_L.
   *Solution.*
   - With equal types 1 and 1, the menu is feasible: both utilities are 0.
   - With types 1 and 2, both types participate, but IC fails, by Theorem 9.3.
   *Checked:* `exercise09_3_reversedQualities`.

Solutions: [`ScreeningOptimality.lean`](../../DomainsTest/Economics/ScreeningOptimality.lean), namespace `MathlibExt.Economics.Screening.Exercises`.

---

## Week 10: Information rent

**Objective.** Derive the rent lower bound and show that the second-best menu attains it.

**Declarations.** In `MathlibExt.Economics.Screening`, used by name rather than re-created:
- `secondBestMenu`, `secondBestMenu_binding`, `secondBestMenu_ir_ic`
- `informationRent_le_utility_high`
- `secondBestMenu_utility_high`

**Lesson.**
- **Theorem 10.1.** Low-type participation and high-type IC imply U_H ≥ θ_H·q_L − t_L = U_L + (θ_H − θ_L)q_L ≥ (θ_H − θ_L)q_L.
- **Theorem 10.2.** At the second-best menu both constraints bind, so U_H = (θ_H − θ_L)q_L.

**Exercises.** Use the one-period model of Week 11: a type-θ buyer values quality q at θq, the seller pays q²/2, and the low and high probabilities are both ½. In the served regime the candidate low quality is θ_L − (p_H/p_L)(θ_H − θ_L).

1. *(Compute.)* Types 2 and 3: find the high type's rent at the second best.
   *Solution.* q_L = 2 − 1 = 1, so the rent is 1·1 = 1.
   *Checked:* `exercise10_1_positiveRent`.

2. *(Prove.)* Types 2 and 3, any menu with q_L = 1 that satisfies low participation and high IC. Show the rent is at least 1.
   *Solution.* Theorem 10.1 gives U_H ≥ (3 − 2)·1 = 1.
   *Checked:* `exercise10_2_rentBound`.

3. *(Break, then boundary.)*
   (a) Types 2 and 3, menu (1, 3, 2, 6): drop low participation.
   (b) Menu (1, 2, 2, 6): drop high IC.
   (c) Types 1 and 2: find the second-best low quantity and the rent.
   *Solution.*
   - (a) IC holds (2 ≤ 3 ≤ 3), but U_L = −1 and U_H = 0 < 1.
   - (b) U_L = 0, but t_H − t_L = 4 > 3, so IC fails, and U_H = 0 < 1. *Checked:* `exercise10_3_missingConstraint`.
   - (c) q_L = 0 and the rent is 0. *Checked:* `exercise10_4_zeroRent`.

---

## Week 11: The optimal menu

**Objective.** Prove that the second-best menu is feasible and globally optimal.

**Declarations.** In `MathlibExt.Economics.Screening`:
- `sellerProfit`
- `sellerProfit_le_bindingTransfers`
- `secondBestMenu_qL_nonneg_iff`, `secondBestMenu_feasible`, `secondBestMenu_optimal`
- `secondBestMenu_qH_efficient`, `secondBestMenu_qL_lt_type`, `secondBestMenu_qL_neg_iff`

**Sources.**
- [MIT 14.124, Lecture Notes 3](https://ocw.mit.edu/courses/14-124-microeconomic-theory-iv-spring-2017/8e0c2484aed6906405ffe7d9ba73375e_MIT14_124S17_LecNote3.pdf), §3.3.1 ("The Basic Model", the one-period full-commitment calculation): the exact linear–quadratic benchmark.
- Bolton and Dewatripont, §2.1 (first best, linear tariffs, optimal nonlinear pricing), for the conceptual treatment. It does not print this exact quadratic specification.

This parameterization is not attributed to a general textbook formula.

**Assumptions.**
- θ_L < θ_H.
- p_L, p_H > 0 with p_L + p_H = 1.
- Region: p_H(θ_H − θ_L) ≤ p_Lθ_L.
- Nonnegative quantities.
- Zero outside option.
- Seller cost q²/2 per type.

**Theorem 11.1.** Let k = θ_L − (p_H/p_L)(θ_H − θ_L). The second-best menu has:
- q_H = θ_H, which is efficient;
- q_L = k, with 0 ≤ k < θ_L, which is distorted downward;
- t_L = θ_L·k;
- t_H = θ_H² − (θ_H − θ_L)k.

This menu is feasible and maximizes expected profit over every feasible menu.

*Proof.* Low participation and high IC bound profit by its value at binding transfers:

p_L(k·q_L − q_L²/2) + p_H(θ_H·q_H − q_H²/2).

The candidate's profit exceeds this bound by

p_L(q_L − k)²/2 + p_H(q_H − θ_H)²/2 ≥ 0.

Feasibility needs k ≥ 0, which is exactly the region condition. ∎

Outside the region, the untruncated candidate has q_L < 0 and is infeasible. This says nothing about the constrained optimum there.

**Exercises.** Probabilities ½ and ½.

1. *(Compute.)* Types 2 and 3: find the menu and the seller's profit.
   *Solution.*
   - k = 1, so the menu is (1, 2) and (3, 8).
   - Profit: ½(2 − ½) + ½(8 − 9/2) = 5/2.
   *Checked:* `exercise11_1_menuEntries`.

2. *(Prove global optimality.)*
   *Solution.* Every feasible menu earns at most 5/2, by `secondBestMenu_optimal`.
   *Checked:* `exercise11_2_globalProfitBound`.

3. *(Break and boundary.)*
   (a) Types 2 and 3, menu (0, 0, 3, 9): sell only to the high type.
   (b) Types 1 and 2: the region holds with equality.
   (c) Types 1 and 3: outside the region.
   *Solution.*
   - (a) The menu is feasible: U_H = 0, and the low type rejects the high contract (6 − 9 < 0). Profit is ½(9 − 9/2) = 9/4 < 5/2, so feasible does not mean optimal. *Checked:* `exercise11_3_feasibleButSuboptimal`.
   - (b) ½·1 = ½·1, so q_L = 0. The menu (0, 0, 2, 4) is optimal with profit 1. *Checked:* `exercise11_4_optimalAtEquality`.
   - (c) q_L = 1 − 2 = −1, so the candidate is infeasible. *Checked:* `exercise11_5_outsideRegion`.

---

## Week 12: Succinct inputs

**Objective.** One agent chooses a bundle of elementary actions under an additive technology given by explicit data.

**Declarations.** In `Domains.Economics.AdditiveContracts.Model`:
- `success`, `cost`, `agentUtility`, `profit`, `BestResponse`, `Selected`
- `thresholdReply`, `agentUtility_eq_sum`, `thresholdReply_bestResponse`
- `BestResponse.subset_thresholdReply`, `thresholdReply_selected`, `thresholdReply_erase_bestResponse`
- `BestResponse.agentUtility_nonneg`

**Setting** ([*Combinatorial Contracts*](https://arxiv.org/abs/2109.14260v2), §2).
- Weights w_i ≥ 0 with Σw_i ≤ 1, and costs c_i > 0.
- Success probability f(S) = Σ_{i∈S} w_i.
- Failure pays 0 and success pays the share α.
- The input is the n pairs (w_i, c_i).

**Theorem 12.1.**
- agentUtility(α, S) = Σ_{i∈S}(αw_i − c_i).
- The threshold bundle S_α = {i : αw_i ≥ c_i} is a best response. Every best response omits each i with αw_i < c_i.
- For α ≤ 1, S_α is selected.
- A threshold item can be removed from the canonical bundle without changing utility; consequently the best response need not be unique.
- Every best response participates at 0, by comparison with the empty bundle.

**Exercises.**

1. *(Compute a tie.)* Items 0 and 1 with w = (½, ¼) and c = (⅛, 3/16), at α = ¼.
   *Solution.*
   - Item 0 nets ¼·½ − ⅛ = 0, and item 1 nets 1/16 − 3/16 < 0.
   - Both {0} and ∅ are best responses.
   - Profit is ¾·½ = 3/8 for {0} and 0 for ∅, so {0} is selected.
   *Checked:* `exercise_twoItems_tie`.

2. *(Prove.)* Prove Theorem 12.1.
   *Solution.* Utility separates by item. Including i changes utility by αw_i − c_i, so i is forced in when this is positive, forced out when negative, and free when zero. Adding a free item with w_i > 0 raises (1 − α)f when α < 1.

3. *(Break additivity: complementarity.)*
   *Setting.* Two items with zero singleton weights and costs ¼ each, but true success 1 only when both are taken.
   *Solution.*
   - At α = ¾ the singleton threshold rule selects ∅, with utility 0.
   - Taking both items gives ¾ − ½ = ¼ > 0.
   *Checked:* `exercise_complementarity_refutes_threshold`.

Solutions: [`AdditiveContracts.lean`](../../DomainsTest/Economics/AdditiveContracts.lean).

---

## Week 13: An exact tractable case

**Objective.** Compute an optimal share exactly from rational inputs, with a candidate count and an operation count.

**Declarations.** In `Domains.Economics.AdditiveContracts.Model`:
- `candidates`, `mem_candidates`, `candidates_length_le`, `candidate_feasible`, `exists_candidate_profit_ge`
- `shareProfit_eq`, `optimalShare`, `optimalShare_best_candidate`, `optimalShare_earliest_maximizer`, `optimalShare_selected`, `optimalShare_maximizes`
- `profitItemEvaluations_eq`, `profitItemEvaluations_le`
- `ratCast`, `ratCast_optimalShare_maximizes`
- `toHiddenAction`, `ratCast_optimalShare_hiddenAction`
- `optimalShare_unrestricted` (module `Domains.Economics.OptimalAdditiveContract`)

**Source.** [*Combinatorial Contracts*](https://arxiv.org/abs/2109.14260v2), §3: Corollary 3.4, Observation 3.5, and the additive calculation that follows.

**Theorem 13.1.** The candidate list consists of 0 and every threshold c_i/w_i ∈ (0, 1] with w_i > 0.
- Repeated thresholds are kept rather than deduplicated.
- The list has at most n + 1 entries.

The maximum candidate score is at least the principal’s profit at any share in [0,1] paired with any weak best response:
- For the proof, put 0 and the distinct feasible thresholds in increasing order. From each such value up to (but not including) the next, the threshold bundle is constant; it is also constant from the last value through 1. The implementation need not sort: it scores candidates in item order after the initial 0.
- On an interval with fixed bundle S, profit is (1 − α)f(S). It decreases as α increases if f(S) > 0 and stays zero if f(S) = 0.
- Hence it is maximized at a candidate.

The procedure:
- uses exact rationals;
- scores each candidate with n item evaluations, at most n(n + 1) in total;
- returns the first candidate with maximal score. This is a tie between commissions in a list, not a tie between the agent’s best responses.

Its rational output earns at least as much as any real linear share in [0,1], including when that share is posted as a wage in the binary hidden-action model. The empty bundle costs zero.

**Theorem 13.2 (`optimalShare_unrestricted`, in `Domains.Economics.OptimalAdditiveContract`).**
- The computed share selects a principal-favorable bundle in the binary hidden-action model.
- Its profit is at least the profit of every nonnegative real wage schedule, failure wages included, evaluated at any weak best response.
- The proof composes the share result with binary dominance (Week 7, `exists_linear_dominating`).

This is one decision maker choosing several actions. It is not a game among several agents.

**Exercises.**

1. *(Compute.)* Week 12 data: list the candidates, the optimal share, its bundle, its profit, and the number of item evaluations.
   *Solution.*
   - The candidates are [0, ¼, ¾].
   - At ¼ the bundle is {0} and profit is 3/8.
   - At ¾ the bundle is {0, 1} and profit is ¼·¾ = 3/16.
   - The optimal share is ¼, with profit 3/8.
   - There are 3·2 = 6 item evaluations.
   *Checked:* `exercise_twoItems_search`.

2. *(Prove.)* Show that no real linear share in [0,1], whether used directly or posted as a binary wage, earns more than 3/8.
   *Solution.* Apply `ratCast_optimalShare_maximizes` and `ratCast_optimalShare_hiddenAction`.
   *Checked:* `exercise_twoItems_real_optimum`, `exercise_twoItems_binary_optimum`.

   Theorem 13.2 then extends the bound 3/8 to every limited-liability wage, failure wages included.
   *Checked:* `DomainsTest.Economics.OptimalAdditiveContract.two_items_unrestricted`.

3. *(Edge cases.)*
   (a) w = (0, ½), c = (¼, 1): every threshold is out of range.
   (b) w = (¼, ¼, ¼), c = (⅛, ⅛, ¼): repeated thresholds and the endpoint 1.
   (c) No items.
   *Solution.*
   - (a) The only candidate is 0. Even α = 1 selects ∅, and profit is 0 (`exercise_all_out_of_range`).
   - (b) The candidates are [0, ½, ½, 1]. At ½ the bundle is {0, 1} with profit ½·½ = ¼. The endpoint scores 0. The optimal share is ½, with 12 item evaluations (`exercise_repeated_and_endpoint`).
   - (c) The candidates are [0], the optimal share is 0, and there are 0 evaluations (`exercise_no_items`).

4. *(Break uniqueness of the best share.)* Keep weights (½, ¼) but set both costs to ⅛. The candidates are [0, ¼, ½] and their profits are [0, 3/8, 3/8]. The algorithm returns ¼, the first maximizing candidate (`exercise_equal_profit_first_candidate`).

Solutions: [exact search and share ties](../../DomainsTest/Economics/AdditiveContracts.lean) and [comparison with every nonnegative binary wage](../../DomainsTest/Economics/OptimalAdditiveContract.lean).

---

## Week 14: Capstone import and research seminar

**Objective.** First, reproduce the hidden-action conclusions through [`examples/ContractTheoryCapstone.lean`](examples/ContractTheoryCapstone.lean). Second, separate profiles of several agents from a single agent's bundle.

**Declarations.** In `Domains.Economics.TeamContracts.Model`:
- `marginal`, `marginalBonus`, `game`
- `isNash_iff_marginal`, `isNash_successOnly_iff`
- `marginalBonus_isNash`, `not_isNash_of_zero_marginal`
- `isLeast_wage`, `exists_limitedLiability_isNash_iff`, `profit_le_marginalBonus`
- `isNash_successOnly_iff_additive`, `profit_marginalBonus_additive`
- `PrincipalFavored`

**Sources.**
- M. Babaioff, J. Chuang and M. Feldman, "Incentives in Peer-to-Peer Systems", *Algorithmic Game Theory* (Cambridge, 2007), ch. 23, §23.6, Claims 23.4–23.5.
- [The survey](https://arxiv.org/abs/2412.16384v1), §5.3.

**Lesson.**
- **Setting.** Each agent i chooses binary effort at cost c_i. The project succeeds with probability f(profile). A contract pays each agent on observed outcomes only.
- **Nash test.** Write Δ_i for i's marginal success. A target profile is a pure Nash equilibrium iff:
  - every working i has c_i ≤ (w_i(success) − w_i(failure))·Δ_i;
  - every shirking agent has the reverse inequality.
- **Theorem 14.1.** Suppose every working agent has positive marginal success or zero cost. Pay a positive-cost worker c_i/Δ_i on success and pay zero to everyone else; no ratio is needed at zero cost and zero marginal success. These bonuses support the target. This schedule is the pointwise least limited-liability contract supporting it, so it maximizes profit at that target.
- **Additive case.** With zero baseline success, unit reward, and strictly positive weights for the active set S, profit at that target is (1 − Σ_{i∈S} c_i/w_i)·Σ_{i∈S} w_i.
- **Two different properties.** A principal-favored profile is a Nash equilibrium with maximal profit among the equilibria of a fixed contract. That differs from guaranteeing that every equilibrium has the target behavior.

**Exercises.**

1. *(Compute; additive weights ⅕, ½ and costs 1/10, ¼ for agents `false` and `true`.)*
   (a) Hire only agent `true`.
   (b) Hire both.
   *Solution.*
   - (a) The bonuses are 0 and ¼ ÷ ½ = ½, so the profile is Nash. Profit is ½·(1 − ½) = ¼ (`additive_singleton_bonus_solution`, `additive_singleton_nash_and_profit_solution`).
   - A failure wage raises the required success wage one-for-one: w(success) ≥ ½ + w(failure) (`additive_failure_wage_solution`).
   - (b) The ratios are ½ and ½, so profit is (1 − 1)·7/10 = 0 (`additive_full_team_profit_solution`).
   - *Contrast:* one agent controlling both actions as a bundle (Week 12) needs only the share ½. Both thresholds equal ½, so the agent is indifferent among all four bundles. With ties broken in the principal’s favor both actions are taken, yielding profit ½·7/10 = 7/20. The team pays the *sum* of the ratios; the bundle pays only the largest.

2. *(Prove: favorable equilibrium versus all equilibria.)*
   *Setting.* AND technology: success 1 iff both agents work, each at cost ¼.
   *Solution.*
   - With bonuses ¼ each and unit reward, all-work is Nash, and it is principal-favored with profit ½ (`and_allWork_favored_solution`).
   - All-shirk is Nash under *every* wage, because a lone deviator does not change success (`and_allShirk_nash_solution`).
   - So no contract makes all-work the only equilibrium (`and_not_allEquilibria_work_solution`).

3. *(Break positive marginals.)* Same AND technology; the target is a single worker.
   *Solution.*
   - The worker's marginal is 0 and the cost is ¼ > 0, so no outcome-only wage, even a negative one, supports the target (`and_singleton_impossible_solution`).
   - If effort is free, a zero payment supports it (`and_free_singleton_solution`).

Solutions: [`TeamContracts.lean`](../../DomainsTest/Economics/TeamContracts.lean).

**Research seminar.** Frontier topics are listed with oracle models, quantifiers and dated status in [Contract theory frontier](contract-theory-frontier.md):
- subadditive multi-agent approximation;
- learning contracts from outcome feedback;
- algorithms beyond additive technologies.

None of them is a course theorem.

## References

- P. Bolton and M. Dewatripont, [*Contract Theory*](https://mitpressbookstore.mit.edu/book/9780262025768), MIT Press, 2005, [§2.1, “The Simple Economics of Adverse Selection,” pp. 47–56](https://librarycatalogue.insead.edu/pdf/49651.pdf).
- MIT 14.124, Spring 2017, [*Lectures on the Theory of Contracts*, Lecture Notes 3](https://ocw.mit.edu/courses/14-124-microeconomic-theory-iv-spring-2017/8e0c2484aed6906405ffe7d9ba73375e_MIT14_124S17_LecNote3.pdf), §3, especially §3.3.1.
- A. Mas-Colell, M. Whinston and J. Green, *Microeconomic Theory*, Oxford University Press, 1995, §6.C.
- P. Dütting, M. Feldman and I. Talgam-Cohen, [*Algorithmic Contract Theory: A Survey*](https://arxiv.org/abs/2412.16384v1), arXiv:2412.16384v1.
- P. Dütting, T. Roughgarden and I. Talgam-Cohen, [*Simple versus Optimal Contracts*](https://arxiv.org/abs/1808.03713v3), arXiv:1808.03713v3.
- P. Dütting, T. Ezra, M. Feldman and T. Kesselheim, [*Combinatorial Contracts*](https://arxiv.org/abs/2109.14260v2), arXiv:2109.14260v2.
- M. Babaioff, J. Chuang and M. Feldman, "Incentives in Peer-to-Peer Systems", in *Algorithmic Game Theory*, Cambridge University Press, 2007, ch. 23.
