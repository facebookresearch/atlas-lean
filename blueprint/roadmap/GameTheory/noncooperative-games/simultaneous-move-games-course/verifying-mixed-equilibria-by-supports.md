# Week 6: Verifying a mixed equilibrium by its supports

A mixed Nash equilibrium is a profile from which no player gains by deviating to any mixture. That is infinitely many conditions. This unit reduces them to finitely many: equalities on the actions a player uses, inequalities on the ones she does not.

## Learning objectives

After this unit you can:

1. define a mixed Nash equilibrium and show that pure deviations suffice to test it;
2. state and prove the support condition in both directions;
3. verify or refute a proposed mixed equilibrium using support equalities and off-support inequalities;
4. recognize when an unplayed action may tie with the played ones, and when an ignored action breaks the equilibrium.

## Prerequisites

- Week 5: mixed profiles, expected payoffs, linearity in one's own mixture.

## Lesson

### Definition and pure deviations

A mixed profile $\sigma$ is a **mixed Nash equilibrium** if for every player $i$ and every $\tau \in \Delta(A_i)$, $U_i(\tau, \sigma_{-i}) \le U_i(\sigma)$.

**Pure deviations suffice.** $\sigma$ is a mixed Nash equilibrium iff $U_i(a, \sigma_{-i}) \le U_i(\sigma)$ for every player $i$ and every pure action $a \in A_i$.

*Proof.* Pure actions are the point masses, so the condition is necessary. Conversely, by linearity $U_i(\tau, \sigma_{-i}) = \sum_a \tau(a) U_i(a, \sigma_{-i}) \le \sum_a \tau(a) U_i(\sigma) = U_i(\sigma)$. ∎

### The support condition

The **support** of $\sigma_i$ is $\{a : \sigma_i(a) > 0\}$.

**Theorem (support condition).** $\sigma$ is a mixed Nash equilibrium iff, for every player $i$, every action in the support of $\sigma_i$ earns at least as much against $\sigma_{-i}$ as every action of $i$: $\sigma_i(a) > 0 \Rightarrow U_i(a, \sigma_{-i}) \ge U_i(b, \sigma_{-i})$ for all $b \in A_i$.

Equivalently, there are numbers $v_i$ with
- **support equalities:** $U_i(a, \sigma_{-i}) = v_i$ for every $a$ in the support of $\sigma_i$, and
- **off-support inequalities:** $U_i(b, \sigma_{-i}) \le v_i$ for every $b$ outside the support,

and then $v_i = U_i(\sigma)$.

*Proof.* Let $M_i = \max_b U_i(b, \sigma_{-i})$. By linearity $U_i(\sigma) = \sum_a \sigma_i(a) U_i(a, \sigma_{-i})$ is a weighted average of the $U_i(a, \sigma_{-i})$ over the support, so $U_i(\sigma) \le M_i$ with equality iff every support action attains $M_i$. By pure deviations, $\sigma$ is an equilibrium iff $M_i \le U_i(\sigma)$ for all $i$, i.e. iff $U_i(\sigma) = M_i$, i.e. iff every support action attains the maximum. Taking $v_i = M_i$ gives the equality/inequality form. Conversely, if numbers $v_i$ satisfy the equalities and inequalities, the support of $\sigma_i$ is nonempty (its weights sum to 1), so $v_i$ is attained by a support action and $v_i = M_i$; and then $U_i(\sigma)$, an average of support payoffs all equal to $v_i$, is $v_i$. ∎

Three remarks.
1. **Indifference on the support.** At an equilibrium every action used with positive probability earns exactly the equilibrium payoff $U_i(\sigma)$.
2. **Unplayed ties are allowed.** An action outside the support may earn exactly $v_i$; the inequality is weak.
3. **No positivity assumption.** The condition does not require every action to be used. A player with a single action satisfies it automatically.

For two players with matrices $A$ (row) and $B$ (column) and mixtures $x, y$, the condition reads: every row $i$ with $x_i > 0$ maximizes $(Ay)_i$, and every column $j$ with $y_j > 0$ maximizes $(B^{\mathsf T} x)_j$ (Savani and von Stengel, Lemma 1).

### A recipe for 2 × 2 games

Guess the supports, write the equalities, solve, then check that the probabilities lie in $[0, 1]$ and that the off-support inequalities hold. If row mixes strictly, the column mixture must make row indifferent; that fixes the column's probabilities, and vice versa. A guess fails if the solution leaves $[0, 1]$, or an unused action earns strictly more.

## Worked example

Rows T, B; columns L, R; utilities (row, column):

| | L | R |
| --- | --- | --- |
| **T** | (2, 1) | (0, 0) |
| **B** | (0, 0) | (1, 2) |

Fully mixed guess, $p = \Pr(T)$, $q = \Pr(L)$. Row indifference: $2q = 1 - q$, so $q = \tfrac13$. Column indifference: $p = 2(1 - p)$, so $p = \tfrac23$. Both lie in $(0, 1)$ and there are no off-support actions, so this is an equilibrium, with payoffs $U_1 = 2q = \tfrac23$ and $U_2 = p = \tfrac23$. Checking the pure cells: (T, L) and (B, R) are also equilibria; (T, R) and (B, L) are not.

## Exercises

**A1.** In the worked example, verify the pure equilibrium (T, L) with the support condition.

**A2.** Show that in a game where player $i$ has one action, the support condition for player $i$ holds for every $\sigma$.

**B1.** Row has actions $r_1, r_2, r_3$ and column has L, R. Row's utilities against (L, R): $r_1$: (1, 1), $r_2$: (1, 1), $r_3$: (2, 2). The column player's utility is 0 everywhere. Consider $x = (\tfrac12, \tfrac12, 0)$ and $y = (1, 0)$ (column plays L). Compute every action's expected payoff and decide whether $(x, y)$ is an equilibrium.

**B2.** Same, but with $r_3$: (1, 1). More generally, with $r_3$: $(w, w)$, for which $w$ is $(x, y)$ an equilibrium?

**B3.** In the worked example, find all equilibria in which exactly one player mixes strictly, or prove there are none.

**C1.** Prove that the set of mixed strategies of player $i$ that are best replies to a fixed $\sigma_{-i}$ is the set of mixtures supported on $\arg\max_b U_i(b, \sigma_{-i})$. Deduce that it is a face of the simplex.

**C2.** Give a 2 × 2 game and a profile in which every support equality holds but an off-support inequality fails.

## Solutions

**A1.** $x = \delta_T$, $y = \delta_L$. Row: $U(T) = 2 \ge U(B) = 0$, and T is the only support action. Column: $U(L) = 1 \ge U(R) = 0$. The condition holds.

**A2.** The only action is in the support and trivially earns at least as much as itself.

**B1.** Row against $y$: $U(r_1) = 1$, $U(r_2) = 1$, $U(r_3) = 2$, and $U_1(x, y) = \tfrac12 + \tfrac12 = 1$. The support equalities hold at level 1, but the off-support action $r_3$ earns $2 > 1$: row gains by deviating to $r_3$. Not an equilibrium, although both supported actions earn the same.

**B2.** Now $U(r_3) = 1 \le 1$: an unplayed tie, allowed. The column player earns 0 from both columns, so L is a best reply. So $(x, y)$ is an equilibrium, with row payoff 1. In general $r_3$ earns $w$, and the profile is an equilibrium iff $w \le 1$.

**B3.** None. If row mixes strictly, column must make row indifferent, which forces $q = \tfrac13$; then column also mixes strictly. If column mixes strictly, $p = \tfrac23$ and row mixes strictly. So in every equilibrium either both mix strictly or both play pure.

**C1.** By linearity a mixture $\tau$ earns $\sum_b \tau(b) U_i(b, \sigma_{-i})$, which equals $\max_b U_i(b, \sigma_{-i})$ iff $\tau$ puts weight only on maximizers. The set of such $\tau$ is the convex hull of those point masses, a face of $\Delta(A_i)$.

**C2.** The worked example with $x = \delta_T$ and $y = \delta_R$: row's support equality is just $U(T) = 0 = v_1$, column's is $U(R) = 0 = v_2$, but row's off-support action B earns $1 > 0$ (and column's L earns $1 > 0$).

## Sources

- Osborne and Rubinstein (1994), §3.1, Lemma 33.2 (characterization of mixed equilibria by supports).
- Savani and von Stengel (2006), §2, Lemma 1 (best response condition for bimatrix games).

## Library pointers

- [Best-response (support) condition](../best-response-condition.md), [indifference on the support](../mixed-equilibrium-support-condition/pure-expected-payoff-eq.md), and [pure deviations suffice](../nash-s-theorem/pure-deviations-suffice-for-mixed-nash-equilibrium.md).
- [Best response condition for bimatrix games](../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash-iff.md) and [support characterization of mixed best responses](../nash-s-theorem/support-characterization-of-mixed-best-responses.md).
- Lean names: `MathlibExt.GameTheory.MixedNashExistence.isMixedNash_iff_support`, `MathlibExt.GameTheory.MixedNashExistence.IsMixedNash.pureExpectedPayoff_eq`, `MathlibExt.GameTheory.MixedNashExistence.isMixedNash_iff_forall_pureExpectedPayoff_le`, `MathlibExt.GameTheory.LemkeHowsonWanted.isBimatrixNash_iff`.

- [`supportGame_tie_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/SupportVerification.lean#L99), [`supportGame_profitable_deviation`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/SupportVerification.lean#L109), [`supportGame_not_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/SupportVerification.lean#L116).
