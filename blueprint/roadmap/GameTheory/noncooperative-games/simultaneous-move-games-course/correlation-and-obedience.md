# Week 8: Correlation and obedience

A mediator draws a profile from a distribution and tells each player privately what to play. If no player ever gains by disobeying her own recommendation, the distribution is a correlated equilibrium. This unit defines obedience carefully, shows that mixed Nash equilibria are the obedient product distributions, and shows that correlation can do strictly more.

## Learning objectives

After this unit you can:

1. define a recommendation law and the obedience inequalities, conditional and unconditional;
2. handle recommendations of probability zero correctly;
3. prove that the product distribution of a mixed Nash equilibrium is a correlated equilibrium;
4. exhibit a correlated equilibrium that is not a product of its marginals, and compare payoffs under correlation and independence.

## Prerequisites

- Week 5: product weights, joint distributions and marginals.
- Week 6: the support condition.

## Lesson

### Recommendation laws and obedience

A **recommendation law** is any probability distribution $\psi$ on pure profiles. Nothing requires it to be independent, and nothing yet requires it to be obeyed.

Player $i$, told to play $j$, compares obeying with switching to $k$. The **unconditional obedience inequality** for $(i, j, k)$ is

$$\sum_{s :\ s_i = j} \psi(s)\, \big[u_i(k, s_{-i}) - u_i(s)\big] \le 0.$$

$\psi$ is a **correlated equilibrium** if this holds for every player $i$ and all actions $j, k \in A_i$ (Hart and Mas-Colell 2000, §2, inequality (2.1b); Osborne and Rubinstein, §3.3).

- If $\psi_i(j) = \Pr(s_i = j) > 0$, dividing by it gives the conditional form: told $j$, the expected gain from switching to $k$, given the recommendation, is at most 0.
- If $\psi_i(j) = 0$, the sum is empty of weight and the inequality reads $0 \le 0$. The unconditional form needs no convention about conditioning on events of probability zero; that is why we use it.

In cost form ($c_i = -u_i$) the inequality becomes $\sum_{s : s_i = j} \psi(s)[c_i(s) - c_i(k, s_{-i})] \le 0$.

### Mixed Nash equilibria are correlated equilibria

**Theorem.** If $\sigma$ is a mixed Nash equilibrium, its product distribution $P_\sigma$ is a correlated equilibrium.

*Proof.* For $(i, j, k)$, the sum factors: $\sum_{s : s_i = j} \sigma_i(j) \prod_{l \ne i} \sigma_l(s_l)\, [u_i(k, s_{-i}) - u_i(j, s_{-i})] = \sigma_i(j)\, [U_i(k, \sigma_{-i}) - U_i(j, \sigma_{-i})]$. If $\sigma_i(j) = 0$ this is 0. Otherwise $j$ is in the support, so it earns the maximal payoff against $\sigma_{-i}$ (week 6) and the bracket is at most 0. ∎

The containment is strict: some correlated equilibria are not products (worked example). The product correlated equilibria are exactly the mixed Nash equilibria (converse: if $P_\sigma$ is obedient, each $j$ with $\sigma_i(j) > 0$ is a best reply to $\sigma_{-i}$ by the same factorization).

### Correlated equilibria and repeated play

For $\varepsilon \ge 0$, $\psi$ is a **correlated $\varepsilon$-equilibrium** if every unconditional obedience sum above is at most $\varepsilon$ instead of 0; $\varepsilon = 0$ is a correlated equilibrium. Correlated equilibria are also what simple learning procedures produce in repeated play. If play over rounds $1, \dots, T$ is $s^1, \dots, s^T$, the empirical distribution puts weight $\tfrac1T$ on each round's profile, and the cumulative conditional regret of player $i$ for replacing $j$ by $k$ is $\sum_{t \le T :\ s^t_i = j} [u_i(k, s^t_{-i}) - u_i(s^t)]$. The empirical distribution is a correlated $\varepsilon$-equilibrium exactly when every cumulative conditional regret is at most $T\varepsilon$, equivalently when every time-averaged regret, as Hart and Mas-Colell normalize it in §3, is at most $\varepsilon$. This course uses that theorem as a pointer; the dynamics are not developed here.

## Worked example: Chicken

Each player chooses *leave* or *stay*. Payoffs (row, column): (leave, leave) = (5, 5), (leave, stay) = (3, 6), (stay, leave) = (6, 3), (stay, stay) = (0, 0). Let $\psi$ put $\tfrac13$ on each of (leave, leave), (leave, stay), (stay, leave) and 0 on (stay, stay).

Obedience for the row player (the column player is symmetric):
- Told *leave* (weight $\tfrac13 + \tfrac13$): obeying gives $\tfrac13 \cdot 5 + \tfrac13 \cdot 3 = \tfrac83$; switching to stay gives $\tfrac13 \cdot 6 + \tfrac13 \cdot 0 = 2$. Gain $2 - \tfrac83 = -\tfrac23 \le 0$.
- Told *stay* (weight $\tfrac13$, column then leaves): obeying gives $\tfrac13 \cdot 6 = 2$; switching gives $\tfrac13 \cdot 5 = \tfrac53$. Gain $-\tfrac13 \le 0$.

So $\psi$ is a correlated equilibrium. Each player's expected payoff is $\tfrac13(5 + 3 + 6) = \tfrac{14}3$.
It is not a product: each player stays with probability $\tfrac13$, so a product with these marginals would give (stay, stay) probability $\tfrac19$, but $\psi$ gives it 0.

## Exercises

**A1.** Common-payoff coordination: both players get $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$. Let $\psi$ be the "shared fair coin": $\tfrac12$ on (T, L) and $\tfrac12$ on (B, R). Check obedience.

**A2.** In A1, let $\psi'$ put $\tfrac12$ on (T, R) and $\tfrac12$ on (B, L). Is it obedient?

**B1.** In A1, compare each player's payoff under $\psi$ with the payoff of the independent half-half mixture. Is the half-half mixture a Nash equilibrium?

**B2.** In Chicken, write the unconditional obedience inequalities for the column player and verify them.

**B3.** Let $\psi$ be any recommendation law in which player $i$ is never told $j$. Show that all inequalities with recommendation $j$ hold, whatever $k$ is.

**C1.** Prove that the set of correlated equilibria of a finite game is a convex polytope, and that it contains every mixed Nash equilibrium's product distribution.

**C2.** Prove the converse claimed in the lesson: if $P_\sigma$ is a correlated equilibrium then $\sigma$ is a mixed Nash equilibrium.

## Solutions

**A1.** Row told T: column plays L; obeying gives $\tfrac12 \cdot 1$, switching to B gives $\tfrac12 \cdot 0$; gain $-\tfrac12$. Told B: column plays R; obeying $\tfrac12$, switching 0; gain $-\tfrac12$. The column player is symmetric. Obedient.

**A2.** Row told T: column plays R; obeying gives 0, switching to B gives $\tfrac12 \cdot 1 = \tfrac12$; gain $\tfrac12 > 0$. Not obedient. Its marginals are again half-half: obedience is not a property of the marginals.

**B1.** Under $\psi$ the payoff is 1 for both (every recommended cell pays 1). Under independent half-half the cells each have weight $\tfrac14$ and the payoff is $\tfrac14 + \tfrac14 = \tfrac12$. The half-half mixture is a Nash equilibrium: against a half-half opponent each action earns $\tfrac12$, so both are best replies. Correlation doubles the payoff here.

**B2.** Column told leave (cells (leave, leave), (stay, leave)): obey $\tfrac13 \cdot 5 + \tfrac13 \cdot 3 = \tfrac83$, switch $\tfrac13 \cdot 6 + \tfrac13 \cdot 0 = 2$, gain $-\tfrac23$. Column told stay (cell (leave, stay)): obey $\tfrac13 \cdot 6 = 2$, switch $\tfrac13 \cdot 5 = \tfrac53$, gain $-\tfrac13$.

**B3.** The sum ranges over profiles with $s_i = j$, all of which have $\psi(s) = 0$, so the left side is 0 and $0 \le 0$.

**C1.** Each inequality is linear in $\psi$, as are $\psi \ge 0$ and $\sum \psi = 1$; finitely many linear inequalities define a polytope (bounded since it lies in the simplex), which is convex. The second statement is the theorem.

**C2.** By the factorization, the inequality for $(i, j, k)$ is $\sigma_i(j)[U_i(k, \sigma_{-i}) - U_i(j, \sigma_{-i})] \le 0$. For $j$ in the support this gives $U_i(j, \sigma_{-i}) \ge U_i(k, \sigma_{-i})$ for all $k$, which is the support condition; week 6 then gives a Nash equilibrium.

## Sources

- Sergiu Hart and Andreu Mas-Colell, *Econometrica* 68 (2000), §2 (definition of correlated equilibrium, inequality (2.1b)) and §3 (the regret characterization used as a pointer).
- Osborne and Rubinstein (1994), §3.3 (correlated equilibrium).

## Library pointers

- [Correlated equilibria](../correlated-equilibria/README.md): [correlated equilibrium](../correlated-equilibria/is-correlated-eq.md), [correlated-equilibrium sums over a recommendation](../correlated-equilibria/sum-mul-switch-gain.md), [mixed Nash equilibria are correlated equilibria](../correlated-equilibria/is-correlated-eq-product-dist-of-is-mixe.md), [the product correlated equilibria are the Nash equilibria](../correlated-equilibria/is-correlated-eq-product-dist-iff.md).
- Chicken: [Aumann's correlated equilibrium of Chicken](../correlated-equilibria/chicken-ce-is-correlated-eq.md) and [it is not a product](../correlated-equilibria/chicken-ce-not-product.md).
- Repeated play, used but not developed here: [no conditional regret characterises correlated equilibria](../correlated-equilibria/is-correlated-eq-empirical-iff.md); the dynamics are in [adaptive heuristics](../adaptive-heuristics/README.md) and [no-regret dynamics](../no-regret-dynamics/README.md).
- Lean names: `MathlibExt.GameTheory.CorrelatedEquilibrium.IsCorrelatedEq` (stated in cost form), `MathlibExt.GameTheory.CorrelatedEquilibrium.sum_mul_switchGain`, `MathlibExt.GameTheory.NashCorrelatedBridge.isCorrelatedEq_productDist_of_isMixedNash`, `MathlibExt.GameTheory.CorrelatedEquilibrium.chickenCE_isCorrelatedEq`, `MathlibExt.GameTheory.CorrelatedEquilibrium.chickenCE_not_product`, `MathlibExt.GameTheory.CorrelatedEquilibrium.isCorrelatedEq_empirical_iff`.

- [`diag_isCorrelatedEq`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/CorrelationObedience.lean#L52), [`antiDiag_not_isCorrelatedEq`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/CorrelationObedience.lean#L84), [`fair_expected_payoff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/CorrelationObedience.lean#L105), [`diag_expected_payoff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/CorrelationObedience.lean#L111).
