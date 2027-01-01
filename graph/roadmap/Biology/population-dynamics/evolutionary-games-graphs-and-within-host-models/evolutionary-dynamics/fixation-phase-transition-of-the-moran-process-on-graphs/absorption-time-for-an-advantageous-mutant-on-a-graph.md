# Bounds on the absorption time of an advantageous mutant on a graph

Let $G$ be a connected simple graph on $n \ge 2$ vertices with smallest degree $\delta$ and largest degree $\Delta$, and let $r > 1$.
In the
[birth-death Moran process](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
on $G$ with mutants of fitness $r$ and residents of fitness $1$, let $\tau$ be the number of steps until there are only mutants or
no mutants, counting the steps that change nothing. For every initial mutant set $S$,

$$
\mathbb{E}_S[\tau] \le \frac{r\, n \Delta^2}{r - 1} \sum_{v \notin S} \frac{1}{\deg v} \le \frac{r}{r - 1} \cdot \frac{n^2 \Delta^2}{\delta} .
$$

So $\mathbb{E}_S[\tau] < \frac{r}{r-1} n^4$ on every connected graph, and if $G$ is regular of degree $d$, then

$$
\mathbb{E}_S[\tau] \le \frac{r}{r - 1}\, d\, n^2 < \frac{r}{r-1}\, n^3 .
$$

## Expansion

A good expansion links pages for the expected absorption time as the least nonnegative solution of its first-step
equations.

## Depends on

- [Transition matrix of the birth-death Moran process with node-dependent fitness](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
- [Tail sum of the recursion outside a set](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time.md)

## Proof depends on

- [Drift of the degree potential in the birth-death Moran process for `r ≥ 1`](../../moran-processes-and-fixation-on-graphs/moran-fixation-on-undirected-graphs/sub-one-div-mul-drift-le.md)
- [Additive drift theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time-le-of-drift.md)

## Sources

- The result is derived here from the linked pages. A version with $n^3$ in place of $n \Delta^2$ is Theorem 9 of J. Díaz, L. A. Goldberg, G. B. Mertzios, D. Richerby, M. Serna and P. G. Spirakis, "Approximating fixation probabilities in the generalized Moran process", *Algorithmica* 69(1) (2014), 78–91, in the numbering of arXiv:1111.3321v3 (not read; unverified).
