# Finite-horizon maximin policies in stochastic games

Let $M$ be a two-player stochastic game, not necessarily fixed-sum, with a nonempty finite state set $S$ and nonempty finite action sets $A$ and $B$. For actions $a\in A$ and $b\in B$ at state $s$, write $r(s,a,b)\in\mathbb{R}$ for the first player's reward and $P_M(s,t,a,b)$ for the probability of moving to $t$. The maximin problem uses the zero-sum payoffs $r$ and $-r$, regardless of the adversary's recorded reward, so the theorem also covers games whose two rewards have no constant sum, such as an induced game of unknown entries. We use the convention that the two actions are drawn independently given the history.

**Theorem.** For every integer $T \ge 1$, backward induction gives a single policy $\pi^*$ that maximizes the guaranteed $T$-step average reward from every starting state.

Set $V_0(s)=0$ for all $s$. For $h=1,\ldots,T$, form the following zero-sum matrix game at each $s$, with the first player choosing the row:

$$Q_h(s)_{ab}=r(s,a,b)+\sum_{t\in S}P_M(s,t,a,b)V_{h-1}(t).$$

Let $V_h(s)$ be its value. Use a fixed rule to select a maximin mixed row strategy for each matrix. At a history of length $n<T$ ending in state $s$, the policy $\pi^*$ plays the strategy selected for $Q_{T-n}(s)$, so $h=T-n$ counts the stages left, the current one included; at longer histories it plays a fixed mixed strategy. For $T=1$ the only matrix to solve at each state is its immediate reward matrix.

Write $U_M(s,\pi,\rho,T)$ for the first player's expected average reward over $T$ stages from $s$ under policies $\pi$ and $\rho$ of the first player and the adversary, respectively, defined from $r$ and $P_M$ alone as for fixed-sum games. Then

$$\min_\rho U_M(s,\pi^*,\rho,T)
=\max_\pi\min_\rho U_M(s,\pi,\rho,T)
=\frac{V_T(s)}{T}\qquad(s\in S).$$

Both optimizations allow randomized policies depending on the entire history.

## Depends on

- [Fixed-sum stochastic game](fixed-sum-stochastic-game.md)
- [Fixed-sum two-player stochastic game](../fixed-sum-stochastic-game.md)
- [History of a fixed-sum stochastic game](../history.md)
- [Policy in a fixed-sum stochastic game](../policy.md)
- [T-step value of a policy pair in a fixed-sum stochastic game](../average-value.md)
- [Guaranteed T-step value in a fixed-sum stochastic game](../guaranteed-value.md)
- [One-stage update in a stochastic game](../../../../../GameTheory/not-yet-classified/part-02/stochastic-value-iteration/update.md)
- [Matrix Game Value](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-value.md)
- [Maximin strategy of a zero-sum matrix game](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/optimal-strategies-of-a-zero-sum-matrix-game-for/is-maximin-strategy.md)

## Proof depends on

- [Von Neumann's minimax theorem](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)
- [Saddle point of a matrix game](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-exists-is-saddle-point-on.md)
- [A deterministic adversary attains the guaranteed value in a fixed-sum stochastic game](../exists-deterministic-minimizer.md)

## Sources

- M. Kearns, Y. Mansour and S. Singh, [*Fast Planning in Stochastic Games*](https://www.cis.upenn.edu/~mkearns/papers/sparsegame.pdf), UAI 2000, author's PDF, §2 (pp. 2–3, zero-sum security strategies, average return and history dependence) and §3 (pp. 3–4, Figure 1 and Theorem 1 with its proof, stated for any, possibly general-sum, stochastic game, specialized to the zero-sum objective). Here $h=1$ denotes the single play indexed by $0$ in the proof, and the recursion uses totals before division by $T$.
- R. I. Brafman and M. Tennenholtz, [*R-max – A General Polynomial Time Algorithm for Near-Optimal Reinforcement Learning*](https://www.jmlr.org/papers/volume3/brafman02a/brafman02a.pdf), *Journal of Machine Learning Research* 3 (2002), §2.1, pp. 216–217 (Definition 1, policies and $U_M$), and §3, p. 219 (planning step).
