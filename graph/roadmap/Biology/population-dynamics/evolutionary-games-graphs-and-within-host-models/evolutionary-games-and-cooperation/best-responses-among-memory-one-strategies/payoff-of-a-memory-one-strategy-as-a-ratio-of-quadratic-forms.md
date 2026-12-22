# Payoff of a memory-one strategy as a ratio of quadratic forms

In the prisoner's dilemma with payoffs $T > R > P > S$ and $2R > T + S$, a **memory-one strategy** is $p = (p_1, p_2, p_3, p_4) \in [0,1]^4$, the probabilities of cooperating after the outcomes $CC, CD, DC, DD$ of the previous round (own move first). Against a memory-one opponent $q$, play is a Markov chain on $\{CC, CD, DC, DD\}$ whose transition matrix has rows

$$\big(p_i q_{\sigma(i)},\ p_i(1 - q_{\sigma(i)}),\ (1 - p_i)q_{\sigma(i)},\ (1 - p_i)(1 - q_{\sigma(i)})\big), \qquad \sigma = (1, 3, 2, 4),$$

since the opponent sees $CD$ and $DC$ swapped. When this chain has a unique stationary vector $v$, the long-run payoff is $u_q(p) = v \cdot (R, S, T, P)$.

**Theorem 1.** There are symmetric $4 \times 4$ matrices $Q, \bar Q$ with zero diagonals, vectors $c, \bar c$ and constants $a, \bar a$, all polynomial in $q$ and the payoffs, such that, for every $p$ whose chain against $q$ has a unique stationary vector,

$$u_q(p) = \frac{\tfrac12\,p\,Q\,p^{\top} + c\,p + a}{\tfrac12\,p\,\bar Q\,p^{\top} + \bar c\,p + \bar a},$$

with $a = -Pq_2 + P + Tq_4$ and $\bar a = -q_2 + q_4 + 1$. Against opponents $q^{(1)}, \dots, q^{(N)}$ (a tournament), each of whose chains with $p$ has a unique stationary vector, the average payoff $\frac1N\sum_i u_{q^{(i)}}(p)$ is the corresponding sum of such ratios.

**Theorem 2 (best responses).** Let $D$ be the set of $p \in [0,1]^4$ whose chains with every $q^{(i)}$ have a unique stationary vector. A best response $p^* = \arg\max_{p \in D}\sum_{i} u_{q^{(i)}}(p)$ lies in the candidate set $S_q$ of points $p \in [0,1]^4$ obtained, for each partition $J \cup K = \{1,2,3,4\}$, by fixing $p_j \in \{0, 1\}$ for $j \in J$ and solving $\partial_{p_k}\sum_i u_{q^{(i)}}(p) = 0$ for $k \in K$, together with the vertices $\{0,1\}^4$.

## Remarks

Glynatsi and Knight define $u_q(p)$ through the probability vector $v$ of the long-run steady state, the solution of $vM=v$ (their Eq. (3)), which presupposes a unique $v$, and state Theorems 1 and 2 without the condition; see the Expansion.

Their Eq. (11) takes $S_q$ within $\mathbb{R}^4$; as a best response lies in $D$, Theorem 2 says the same with $S_q$ taken within $[0,1]^4$, which contains $D$.

## Depends on

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-stationary.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md)

## Expansion

Without a unique stationary vector the payoff is not determined (derived): for $p = q = (1,0,0,0)$ both $CC$ and $DD$ are absorbing, with payoffs $R$ and $P$, and $p = (1,1,0,0)$, which repeats its own last move, never leaves $\{CC, CD\}$ or $\{DC, DD\}$, whatever $q$ is; in both cases the denominator of Theorem 1 vanishes.

The stationary distribution of the four-state chain is a ratio of determinants by Cramer's rule; each transition entry is affine in each $p_i$ and no product $p_i p_i$ appears in any minor, which leaves only cross terms $p_i p_j$ and gives zero diagonals. Glynatsi and Knight check numerically that $u_q$ is not concave for a single opponent, which indicates several local optima; against unconditional cooperation, $(0,0,0,0)$, $(\tfrac12, 0, 0, 0)$ and $(\tfrac12, 0, 0, \tfrac12)$ are all best responses. So a best response, a maximum over $D$, is found by Karush–Kuhn–Tucker reasoning on the box: on each face some coordinates sit at bounds and the others satisfy first-order conditions, a system of polynomial equations after clearing the positive denominators. Evaluating the objective on $S_q \cap D$ yields best responses that are generally not zero-determinant (extortionate) strategies, and in multi-opponent settings memory-one best responses can be outperformed by optimized strategies with longer memory.

## Sources

- N. E. Glynatsi, V. A. Knight, "Using a theory of mind to find best responses to memory-one strategies", Scientific Reports 10 (2020) 17287, Eqs. 1–14 (Eq. (3) for $u_q(p)$, Eq. (11) for $S_q$, Eq. (14) for the critical points), Theorem 1 and Theorem 2, <https://doi.org/10.1038/s41598-020-74181-y>, PMCID PMC7560663, read in that open-access copy; the proofs, in its Supplementary Information, read in the authors' arXiv version 3, <https://arxiv.org/abs/1911.12112v3>, Appendices 5.1 and 5.2.
