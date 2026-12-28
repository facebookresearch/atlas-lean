# Worst-case absorption time of the Moran process on graphs

For $r > 0$ and $n \ge 2$ let $T_r(n)$ be the largest expected number of steps, over all connected simple graphs on $n$ vertices, until
the
[birth-death Moran process](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
with mutants of fitness $r$ and residents of fitness $1$, started from one mutant at a uniformly random vertex, has only mutants
or no mutants. All updates count as steps, also those that change nothing. The statement considered here is: for every $r > 0$
with $r \ne 1$ there is a constant $C_r$ with

$$
T_r(n) \le C_r\, n^3 \qquad \text{for all } n \ge 2 .
$$

## Depends on

- [Transition matrix of the birth-death Moran process with node-dependent fitness](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)
- [Tail sum of the recursion outside a set](../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time.md)

## What would settle it

For $r > 1$, prove $\exists C_r\, \forall G,\ \mathbb{E}[\tau_{\mathrm{abs}}] \le C_r n^3$, or give a graph family with a supercubic expectation. Count all Moran updates, including updates that do not change the state, rather than silently changing the time unit.

## Status

The cited sources, in the versions cited, record the partial results below; they do not pose the question in this form, and this page does not certify its present status. This status evidence is older or incomplete; check later literature before relying on it.

Goldberg, Lapinskas and Richerby prove that the expected absorption time is at most n^3 exp(O((log log n)^3)) for every positive r ≠ 1 and exhibit graphs where it is Ω(n^3).

Partial results on other pages. For one initial mutant at a uniformly random vertex, the bounds $\frac{1}{1-r} n^3$ for $r < 1$ and
$\frac{r}{r-1} n^4$ for $r > 1$ are Corollaries 8 and 10 of Díaz et al. (2014) (not read; unverified).

- For $r < 1$ it holds with $C_r = \frac{1}{1 - r}$: [Cubic bound on the absorption time of a disadvantageous mutant on a graph](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics/fixation-phase-transition-of-the-moran-process-on-graphs/absorption-time-for-a-disadvantageous-mutant-on-a-graph.md).
- For $r > 1$ the same bound with $C_r = \frac{r}{r - 1}$ holds for the maximum over regular graphs only, and $T_r(n)$ is at most
  $\frac{r}{r-1} n^4$: [Bounds on the absorption time of an advantageous mutant on a graph](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics/fixation-phase-transition-of-the-moran-process-on-graphs/absorption-time-for-an-advantageous-mutant-on-a-graph.md).
- For $r > 1$ the exponent $3$ cannot be lowered:
  [Cubic absorption time of the Moran process on the double star](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics/fixation-phase-transition-of-the-moran-process-on-graphs/cubic-absorption-time-on-the-double-star.md).

The expected absorption time controls evolutionary timescales and the cost of simulations.

This page records the statement above as a research target; it does not assert it, and it does not certify its present status.

## Sources

- Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions of the Moran Process and Algorithmic Consequences*, arXiv:1804.02293v4 (2019), §1, Theorem 1. <https://arxiv.org/abs/1804.02293v4>
- J. Díaz, L. A. Goldberg, G. B. Mertzios, D. Richerby, M. Serna and P. G. Spirakis, "Approximating fixation probabilities in the generalized Moran process", *Algorithmica* 69(1) (2014), 78–91, Corollaries 8 and 10 in the numbering of arXiv:1111.3321v3 (not read; unverified).
