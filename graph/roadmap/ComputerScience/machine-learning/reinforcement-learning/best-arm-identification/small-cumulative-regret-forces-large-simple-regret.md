# Small cumulative regret forces large simple regret

Let $K \ge 3$, fix a forecaster for $K$ arms, and write $r_n$ and $R_n$ for its
[simple and cumulative regrets](simple-regret-of-a-forecaster.md) at round $n$. Suppose that a function
$\varepsilon : \{1, 2, \dots\} \to \mathbb{R}$ controls its cumulative regret on every Bernoulli bandit: whatever the
Bernoulli laws $\nu_1, \dots, \nu_K$ of the arms, some $C \ge 0$ gives $\mathbb{E} R_n \le C \varepsilon(n)$ for all
$n \ge 1$. Take any $K$ Bernoulli laws whose parameters are pairwise distinct and differ from $1$. Then, for some
assignment of these laws to the arms and some $D \ge 0$, every $n \ge 1$ has

$$
\mathbb{E} r_n \ge \frac{\Delta}{2} e^{-D \varepsilon(n)},
$$

where $\Delta = \min_{i : \Delta_i > 0} \Delta_i$ is the smallest positive gap of that assignment.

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

- S. Bubeck, R. Munos and G. Stoltz, "Pure exploration in finitely-armed and continuous-armed bandits", *Theoretical Computer Science* 412(19) (2011), 1832–1852; the version read is arXiv:0802.2655v6, whose numbering and pages are used here, <https://arxiv.org/abs/0802.2655v6>: the minimal gap $\Delta$ (p. 5) and Section 3, Theorem 1 (p. 6), whose conclusion concerns a collection of laws taken without an order (pp. 6–7).
