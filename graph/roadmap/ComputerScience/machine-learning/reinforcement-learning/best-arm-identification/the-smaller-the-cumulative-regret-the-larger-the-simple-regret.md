# The smaller the cumulative regret, the larger the simple regret

Let $K \ge 3$, fix a forecaster for $K$ arms, and let $r_n$ and $R_n$ be its
[simple and cumulative regrets](simple-regret-of-a-forecaster.md) at round $n$. Let $\varepsilon : \{1, 2, \dots\} \to \mathbb{R}$
be a function such that, for all Bernoulli distributions $\nu_1, \dots, \nu_K$ on the rewards, there exists a constant
$C \ge 0$ with $\mathbb{E} R_n \le C \varepsilon(n)$ for every $n \ge 1$. Then, for every set of $K$ Bernoulli
distributions on the rewards with parameters that are all distinct and all different from $1$, there exist a constant
$D \ge 0$ and an ordering $\nu_1, \dots, \nu_K$ of these distributions such that, for every $n \ge 1$,

$$
\mathbb{E} r_n \ge \frac{\Delta}{2} e^{-D \varepsilon(n)},
$$

where $\Delta = \min_{i : \Delta_i > 0} \Delta_i$ is the smallest positive gap.

## Depends on

- [Simple regret of a forecaster](simple-regret-of-a-forecaster.md)

## Proof depends on

- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Pull count of an arm](../multi-armed-bandits/canonical-bandit-model/pull-count.md)
- [Regret decomposition for stochastic bandits](../multi-armed-bandits/regret-decomposition-for-stochastic-bandits.md)

The source's proof replaces the distributions of the best and the worst arms by the Dirac mass at $0$, compares the
likelihoods of the histories under the two models through the pull counts, and bounds the resulting expectations by Jensen's inequality and by
the cumulative regret, through the expected pull counts (pp. 7–9).

## Sources

- S. Bubeck, R. Munos and G. Stoltz, "Pure exploration in finitely-armed and continuous-armed bandits", *Theoretical Computer Science* 412(19) (2011), 1832–1852; the version read is arXiv:0802.2655v6, whose numbering and pages are used here, <https://arxiv.org/abs/0802.2655v6>: the minimal gap $\Delta$ (p. 5) and Section 3, Theorem 1 (p. 6), stated for sets, that is unordered collections, of distributions (pp. 6–7).
