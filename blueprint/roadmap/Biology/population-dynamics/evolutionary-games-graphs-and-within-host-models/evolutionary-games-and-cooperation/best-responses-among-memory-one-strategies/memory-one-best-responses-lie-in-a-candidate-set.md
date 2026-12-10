# Memory-one best responses lie in a candidate set

This page concerns best responses in the iterated prisoner's dilemma: which memory-one strategy maximizes the total long-run payoff against a given set of memory-one opponents, and where in the box $[0,1]^4$ of strategies such a maximizer can be looked for.

In the prisoner's dilemma with payoffs $T > R > P > S$ and $2R > T + S$, a **memory-one strategy** is $p = (p_1, p_2, p_3, p_4) \in [0,1]^4$, the probabilities of cooperating after the outcomes $CC, CD, DC, DD$ of the previous round (own move first). Against a memory-one opponent $q = (q_1, q_2, q_3, q_4)$, given in the same way from the opponent's side, play is a Markov chain on $\{CC, CD, DC, DD\}$ whose transition matrix has, for $i = 1, \dots, 4$, the $i$-th row

$$\big(p_i q_{\sigma(i)},\ p_i(1 - q_{\sigma(i)}),\ (1 - p_i)q_{\sigma(i)},\ (1 - p_i)(1 - q_{\sigma(i)})\big), \qquad \sigma = (1, 3, 2, 4),$$

since the opponent sees $CD$ and $DC$ swapped. When this chain has a unique stationary vector $v$, the long-run payoff is $u_q(p) = v \cdot (R, S, T, P)$. The opponents of a tournament are memory-one strategies $q^{(1)}, \dots, q^{(N)}$, and $u_{q^{(i)}}(p)$ is the payoff of $p$ against $q^{(i)}$; by [Memory-one payoff as a ratio of quadratic forms](memory-one-payoff-as-a-ratio-of-quadratic-forms.md) each is a ratio of quadratic forms in $p$, and $\partial_{p_k}$ is the partial derivative in the $k$-th coordinate of $p$. A partition $J \cup K = \{1,2,3,4\}$ has disjoint, possibly empty, parts $J$ and $K$.

**Theorem.** Let $D$ be the set of $p \in [0,1]^4$ whose chains with every $q^{(i)}$ have a unique stationary vector. A best response $p^* = \arg\max_{p \in D}\sum_{i} u_{q^{(i)}}(p)$ lies in the candidate set $S_q$ of points $p \in [0,1]^4$ obtained, for each partition $J \cup K = \{1,2,3,4\}$, by fixing $p_j \in \{0, 1\}$ for $j \in J$ and solving $\partial_{p_k}\sum_i u_{q^{(i)}}(p) = 0$ for $k \in K$, together with the vertices $\{0,1\}^4$.

## Remarks

Glynatsi and Knight define $u_q(p)$ through "the long run steady state probability vector $v$, which is the solution to $vM=v$" (their Eq. (3)), which presupposes a unique $v$, and state their Theorem 2 without the condition.

Their Eq. (11) takes $S_q$ within $\mathbb{R}^4$; as a best response lies in $D$, the Theorem says the same with $S_q$ taken within $[0,1]^4$, which contains $D$.

## Depends on

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../../Analysis/convex-analysis-and-variations/karush-kuhn-tucker-inequality.md)
- [Memory-one payoff as a ratio of quadratic forms](memory-one-payoff-as-a-ratio-of-quadratic-forms.md)

## Expansion

Glynatsi and Knight check numerically that $u_q$ is not concave for a single opponent, which indicates several local optima; against unconditional cooperation, $(0,0,0,0)$, $(\tfrac12, 0, 0, 0)$ and $(\tfrac12, 0, 0, \tfrac12)$ are all best responses. So a best response, a maximum over $D$, is found by Karush–Kuhn–Tucker reasoning on the box: on each face some coordinates sit at bounds and the others satisfy first-order conditions, a system of polynomial equations after clearing the positive denominators. Evaluating the objective on $S_q \cap D$ yields best responses that are generally not zero-determinant (extortionate) strategies, and in multi-opponent settings memory-one best responses can be outperformed by optimized strategies with longer memory.

## Sources

- N. E. Glynatsi, V. A. Knight, "Using a theory of mind to find best responses to memory-one strategies", Scientific Reports 10 (2020) 17287, Theorem 2 (Eq. (11) for $S_q$), <https://doi.org/10.1038/s41598-020-74181-y>, PMCID PMC7560663, read in that open-access copy; the authors' arXiv version 3, <https://arxiv.org/abs/1911.12112v3>.
