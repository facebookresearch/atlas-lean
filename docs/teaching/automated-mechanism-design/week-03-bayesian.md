# Week 3 — Bayesian incentives and participation

[Course overview](../automated-mechanism-design.md) · Previous: [Week 2](week-02-deviations.md) · Next: [Week 4](week-04-representation.md)

**Prerequisites.** Weeks 1–2 and conditional probability.

**Lean prerequisites.**

- [`interimUtility`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L128) (Lean definition): the **unnormalized** sum `∑_{θ : θ_i = s} p(θ) u_i(θ, h(θ))`, which equals the marginal of `s` times Myerson's conditional expected payoff [M79, §2, eq. (5), p. 63] whenever that marginal is positive (Myerson's conditional probabilities divide by the own-type marginal, §1, eq. (3)). At a zero marginal the sum is 0; that is this course's convention, not a statement about a conditional probability that Myerson defines by division. See the [blueprint notes](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/interim-utility.md).
- [`IsBayesIncentiveCompatible`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L150) (Lean definition; [M79, eq. (6)]).
- [`isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L195) (Lean theorem: with private values, DSIC implies Bayesian incentive compatibility (BIC) for every prior). See the [blueprint notes](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-bayes-incentive-compatible-of-is-domi.md).

**Objectives.**

1. Write BIC and interim participation as prior-weighted sums over own-type *fibers* `{r : r_i = s}`.
2. Relate conditional and unnormalized constraints, including fibers of zero mass.
3. Separate each Bayesian notion from its ex-post counterpart with explicit examples.

## Lesson

Fix agent `i` and an own type `s`. The **fiber** is `F_i(s) = {r ∈ R : r_i = s}`, and its mass is `m_i(s) = ∑_{r ∈ F_i(s)} π(r)`.

- **BIC row `(i, s → a)`:** `∑_{r ∈ F_i(s)} π(r) [U_i(s; (a, r_{−i})) − U_i(s; r)] ≤ 0`.
- **Interim IR row `(i, s)`:** `∑_{r ∈ F_i(s)} π(r) U_i(s; r) ≥ 0`.

These are the unnormalized forms that the Lean `interimUtility` uses. The prior is joint: the fiber sum uses `π(r)` itself, not a product of marginals.

**Three facts.**

1. *Ex-post IR implies interim IR.* Each term `π(r) U_i(r_i; r)` is a nonnegative number times a nonnegative number.
2. *Positive mass.* If `m_i(s) > 0`, dividing both sides of a BIC or interim IR row by `m_i(s)` gives the conditional-expectation form, and the direction of the inequality is unchanged.
3. *Zero mass.* If `m_i(s) = 0`, then `π(r) = 0` for every `r ∈ F_i(s)`, because the terms are nonnegative and sum to zero. Both sides of every row `(i, s → a)` are then exactly 0, so the rows for type `s` are vacuous. **But** `s` remains a report that other types can deviate *to*. The rows `(i, s' → s)` for positive-mass `s'` involve the table at profiles whose `i`-th coordinate is `s`.

## Exercises

**3.1 (warm-up).** Prove fact 1 and fact 3.

*Answer.* Fact 1: `U_i(s; r) ≥ 0` and `π(r) ≥ 0` for each `r ∈ F_i(s)`, so their product is nonnegative, and so is the sum. Fact 3: a sum of nonnegative terms that equals 0 has every term equal to 0. Each term of each BIC side has the form `π(r)·(…)`, so each side is `0`, and `0 ≤ 0`.

**3.2 (derivation: BIC but not DSIC).** Agent 1 is the running buyer with types `L = 1` and `H = 3`. Agent 2 has types `{x, y}` and gets utility 0 from every outcome. Agent 1's contract `(x_1, t_1)` at each profile is

| profile | `(L, x)` | `(H, x)` | `(L, y)` | `(H, y)` |
|---|---|---|---|---|
| `(x_1, t_1)` | `(1, 0)` | `(1, 1)` | `(0, 0)` | `(1, 1)` |

Use the independent uniform prior (each profile `1/4`). Show that the table is BIC and ex-post IR but not DSIC.

*Answer.* The truthful utilities are `U(L;(L,x)) = 1`, `U(H;(H,x)) = 2`, `U(L;(L,y)) = 0` and `U(H;(H,y)) = 2`, all nonnegative, so the table is ex-post IR.

- `H → L`: truth `1/4·2 + 1/4·2 = 1` and deviation `1/4·(3 − 0) + 1/4·0 = 3/4`. The row holds.
- `L → H`: truth `1/4·1 + 1/4·0 = 1/4` and deviation `1/4·(1 − 1) + 1/4·(1 − 1) = 0`. The row holds.
- Agent 2's rows are `0 ≤ 0`.

So the table is BIC. It is not DSIC: at `(H, x)`, which has mass `1/4 > 0`, reporting `L` gives `3 > 2`.

**3.3 (derivation: interim IR but not ex-post IR).** Change the `H` entries to `(H, x) ↦ (1, 4)` and `(H, y) ↦ (1, 0)`. Show interim IR for `H` under the uniform prior, and the failure of ex-post IR.

*Answer.* Interim: `1/4·(3 − 4) + 1/4·(3 − 0) = 1/2 ≥ 0`. Ex post: at `(H, x)`, which has mass `1/4`, the utility is `−1 < 0`.

**3.4 (falsification: marginals are not enough).** Keep the table of 3.2 and compare two correlated priors that have the same uniform marginals:
`C1: π(H, y) = π(L, x) = 1/2` and `C2: π(H, x) = π(L, y) = 1/2`.

*Answer.*

- `C1`. `H`: truth `1/2·2 = 1`, deviation `1/2·0 = 0`. `L`: truth `1/2·1 = 1/2`, deviation `1/2·(1 − 1) = 0`. The table is BIC.
- `C2`. `H`: truth `1/2·2 = 1`, deviation `1/2·3 = 3/2 > 1`. The table is **not** BIC.

The three priors have identical marginals, yet BIC holds under two of them and fails under one. A Bayesian constraint must be stated with the joint prior.

**3.5 (falsification: a zero-mass type is still a report).** One buyer has types `L = 1`, `H = 3` and `M = 2`, with `π(L) = π(H) = 1/2` and `π(M) = 0`. The rows are `L ↦ (0, 0)`, `H ↦ (1, 3)` and `M ↦ (1, 0)`. Which constraints are vacuous? Is the table BIC?

*Answer.* Every row `M → ·` is `0 ≤ 0`. The row `H → M` is not vacuous: truth `1/2·(3 − 3) = 0` and deviation `1/2·(3 − 0) = 3/2 > 0`. The table is not BIC. Discarding report `M` because it has zero probability would wrongly accept this table.

## Independent problem

Under the prior `C1` of 3.4, the table of 3.2 is BIC even though `H` gains by lying at `(H, x)`. Explain why this violation is invisible to every Bayesian row under `C1`, and why it is visible to DSIC.

*Answer key.* `π(H, x) = 0` under `C1`, so the profile `(H, x)` contributes 0 to every fiber sum. DSIC quantifies over all profiles regardless of prior, so it sees the violation.

## Boundary

Interim participation and BIC are statements about fiber sums under the joint prior. They do not imply their ex-post counterparts (3.2 and 3.3), and they depend on more than the marginals (3.4). A zero-mass type imposes no constraint of its own but remains available as a deviation (3.5).

## Formal statements

- Lesson: [`interimUtility`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L128) (Lean definition), [`isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L195) (Lean theorem), [`Participates.interim`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L183) (Lean theorem), [`conditional_le_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L200) (Lean theorem), [`interimUtility_eq_zero_of_zero_mass`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L190) (Lean theorem), [`bic_ruleOfRows_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L155) (Lean theorem), [`bic_row_iff_conditional`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L570) (Lean theorem), [`bic_row_of_null_fiber`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L583) (Lean theorem).
- Lesson, fact 2: [`conditional_le_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L200) (Lean theorem), [`bic_row_iff_conditional`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L570) (Lean theorem).
- Lesson, fact 3: [`prior_eq_zero_of_zero_marginal`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L596) (Lean theorem), [`bic_row_of_zero_marginal`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L603) (Lean theorem), [`rowCoeff_bic_of_zero_marginal`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L614) (Lean theorem), [`interimUtility_eq_zero_of_zero_mass`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L190) (Lean theorem), [`ex3_5`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L142) (Lean theorem). Note: A nonnegative zero marginal forces every weight in the fiber to zero, so both sides of each own Bayesian row and the interim participation row vanish, and the compiled row is the zero vector; false reports still range over every type. The deviation-target half is the lesson instance of Exercise 3.5.
- Exercise 3.1: [`Participates.interim`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L183) (Lean theorem), [`interimUtility_eq_zero_of_zero_mass`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L190) (Lean theorem).
- Exercise 3.2: [`ex3_2`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L118) (Lean theorem). Note: Lesson instance itself, in the general compiler semantics (agent 1 is a dummy).
- Exercise 3.3: [`ex3_3`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L126) (Lean theorem).
- Exercise 3.4: [`ex3_4`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L134) (Lean theorem).
- Exercise 3.5: [`ex3_5`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L142) (Lean theorem).
- Independent problem: [`ex3_indep`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L145) (Lean theorem).
