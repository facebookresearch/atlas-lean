# Cubic bound on the absorption time of a disadvantageous mutant on a graph

Let $G$ be a connected simple graph on $n \ge 2$ vertices with largest degree $\Delta$, and let $0 < r < 1$. In the
[birth-death Moran process](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
on $G$ with mutants of fitness $r$ and residents of fitness $1$, let $\tau$ be the number of steps until there are only mutants or
no mutants, counting the steps that change nothing. Started from the mutant set $S$, it satisfies

$$
\mathbb{E}_S[\tau] \le \frac{n \Delta^2}{1 - r} \sum_{v \in S} \frac{1}{\deg v} .
$$

In particular $\mathbb{E}[\tau] \le \dfrac{n(n-1)^2}{1-r}$ if the process starts from one mutant, at any vertex.

## Expansion

A good expansion links pages for the expected absorption time as the least nonnegative solution of its first-step
equations.

## Depends on

- [Transition matrix of the birth-death Moran process with node-dependent fitness](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
- [Tail sum of the recursion outside a set](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time.md)

## Proof depends on

- [Expected one-step change of the degree potential in the birth-death Moran process](../../moran-processes-and-fixation-on-graphs/moran-fixation-on-undirected-graphs/sum-transition-matrix-mul-potential.md)
- [Additive drift theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time-le-of-drift.md)

## Sources

- The result is derived here from the linked pages. A version with $n^3$ in place of $n \Delta^2$ is Theorem 7 of J. Díaz, L. A. Goldberg, G. B. Mertzios, D. Richerby, M. Serna and P. G. Spirakis, "Approximating fixation probabilities in the generalized Moran process", *Algorithmica* 69(1) (2014), 78–91, in the numbering of arXiv:1111.3321v3 (not read; unverified).
