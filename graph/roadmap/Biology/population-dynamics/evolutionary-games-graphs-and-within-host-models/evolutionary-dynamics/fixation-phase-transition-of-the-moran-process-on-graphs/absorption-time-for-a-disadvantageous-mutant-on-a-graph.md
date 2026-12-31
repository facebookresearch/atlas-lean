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

- Formalize the statement.

## Depends on

- [Transition matrix of the birth-death Moran process with node-dependent fitness](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
- [Tail sum of the recursion outside a set](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time.md)

## Proof depends on

- [Expected one-step change of the degree potential in the birth-death Moran process](../../moran-processes-and-fixation-on-graphs/moran-fixation-on-undirected-graphs/sum-transition-matrix-mul-potential.md), for the expected change $\frac{r-1}{n+(r-1)|S|}\,\mathrm{Dr}(S,V\setminus S)$ of $\varphi(S)=\sum_{v\in S}1/\deg v$ in one step.
- [Additive drift theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time-le-of-drift.md), with $A=\{\emptyset,V\}$, $g=\varphi\ge0$ and $c=(1-r)/(n\Delta^2)$, for the bound $\varphi(S)/c$ on the tail sum.
- [First-step recursion outside a set](../../../../../Probability/markov-chains/foster-lyapunov-criteria/hitting-survival.md), [Finite-horizon law of a Markov chain with transition rewards](../../../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/path-law.md) and [Tail-sum formula for a random time](../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md), for identifying the tail sum with $\mathbb E_S[\tau]$: the path-law page reads entry $(T,S)$ for a move from $S$ to $T$, so it is applied to the transpose $P^{\top}$ with reward law $\delta_0$, keeping the state coordinates, while $P$ itself is unchanged in the drift and the survival recursion; conditioning on the first step in that path law gives $\Pr_S(\tau>t+1)=\sum_TP(S,T)\Pr_T(\tau>t)$ for $S\notin A$, so by induction on $t$ the recursion is $\Pr_S(\tau>t)$; each event $\{\tau>t\}$ is a finite union of cylinder sets on the finite state space, hence measurable; and the expectation of $\tau$ is the sum of these probabilities.
- [An edge leaves every nonempty proper vertex set of a preconnected graph](../../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-adj-of-mem-of-not-mem.md), for an edge between $S$ and $V\setminus S$ when $\emptyset\ne S\ne V$.
- Each row of the transition matrix sums to $1$ for positive fitness when every vertex has a neighbour, as $\sum_v q(u,v)=1$ for each $u$ and the reproducer weights sum to $1$ (plain text; Mathlib, `Finset.sum_comm`, `Finset.sum_div`); in a connected graph on $n\ge2$ vertices $1\le\deg v\le\Delta\le n-1$ (plain text; Mathlib, `SimpleGraph.Preconnected.degree_pos_of_nontrivial`, `SimpleGraph.degree_le_maxDegree`, `SimpleGraph.degree_lt_card_verts`); and $\mathrm{Dr}(S,V\setminus S)\ge1/\Delta^2$, as one of its nonnegative terms is $1/(\deg x\deg y)\ge1/\Delta^2$ (plain text; Mathlib, `Finset.single_le_sum`, `one_div_le_one_div_of_le`).

## Sources

- The result is derived here from the linked pages. A version with $n^3$ in place of $n \Delta^2$ is Theorem 7 of J. Díaz, L. A. Goldberg, G. B. Mertzios, D. Richerby, M. Serna and P. G. Spirakis, "Approximating fixation probabilities in the generalized Moran process", *Algorithmica* 69(1) (2014), 78–91, in the numbering of arXiv:1111.3321v3 (not read; unverified).
