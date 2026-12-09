# Memory-one payoff as a ratio of quadratic forms

This page concerns the long-run payoff of a memory-one strategy in the iterated prisoner's dilemma, against one memory-one opponent or against several in a tournament, and asks what algebraic form that payoff takes as a function of the player's four cooperation probabilities.

In the prisoner's dilemma with payoffs $T > R > P > S$ and $2R > T + S$, a **memory-one strategy** is $p = (p_1, p_2, p_3, p_4) \in [0,1]^4$, the probabilities of cooperating after the outcomes $CC, CD, DC, DD$ of the previous round (own move first); it is written as a row vector, and $p^{\top}$ is its transpose. Against a memory-one opponent $q = (q_1, q_2, q_3, q_4)$, given in the same way from the opponent's side, play is a Markov chain on $\{CC, CD, DC, DD\}$ whose transition matrix has, for $i = 1, \dots, 4$, the $i$-th row

$$\big(p_i q_{\sigma(i)},\ p_i(1 - q_{\sigma(i)}),\ (1 - p_i)q_{\sigma(i)},\ (1 - p_i)(1 - q_{\sigma(i)})\big), \qquad \sigma = (1, 3, 2, 4),$$

since the opponent sees $CD$ and $DC$ swapped. When this chain has a unique stationary vector $v$, the long-run payoff is $u_q(p) = v \cdot (R, S, T, P)$.

**Theorem.** There are symmetric $4 \times 4$ matrices $Q, \bar Q$ with zero diagonals, vectors $c, \bar c$ and constants $a, \bar a$, all polynomial in $q$ and the payoffs, such that, for every $p$ whose chain against $q$ has a unique stationary vector,

$$u_q(p) = \frac{\tfrac12\,p\,Q\,p^{\top} + c\,p + a}{\tfrac12\,p\,\bar Q\,p^{\top} + \bar c\,p + \bar a},$$

with $a = -Pq_2 + P + Tq_4$ and $\bar a = -q_2 + q_4 + 1$. Against opponents $q^{(1)}, \dots, q^{(N)}$ (a tournament), each of whose chains with $p$ has a unique stationary vector, the average payoff $\frac1N\sum_i u_{q^{(i)}}(p)$ is the corresponding sum of such ratios.

## Remarks

Glynatsi and Knight define $u_q(p)$ through "the long run steady state probability vector $v$, which is the solution to $vM=v$" (their Eq. (3)), which presupposes a unique $v$, and state their Theorem 1 without the condition; see the Expansion.

## Depends on

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)

## Proof depends on

None.

## Expansion

Without a unique stationary vector the payoff is not determined (derived): for $p = q = (1,0,0,0)$ both $CC$ and $DD$ are absorbing, with payoffs $R$ and $P$, and $p = (1,1,0,0)$, which repeats its own last move, never leaves $\{CC, CD\}$ or $\{DC, DD\}$, whatever $q$ is; in both cases the denominator of the Theorem vanishes.

The stationary distribution of the four-state chain is a ratio of determinants by Cramer's rule; each transition entry is affine in each $p_i$ and no product $p_i p_i$ appears in any minor, which leaves only cross terms $p_i p_j$ and gives zero diagonals.

## Sources

- N. E. Glynatsi, V. A. Knight, "Using a theory of mind to find best responses to memory-one strategies", Scientific Reports 10 (2020) 17287, Theorem 1 and Eq. (9), <https://doi.org/10.1038/s41598-020-74181-y>, PMCID PMC7560663, read in that open-access copy; the authors' arXiv version 3, <https://arxiv.org/abs/1911.12112v3>.
