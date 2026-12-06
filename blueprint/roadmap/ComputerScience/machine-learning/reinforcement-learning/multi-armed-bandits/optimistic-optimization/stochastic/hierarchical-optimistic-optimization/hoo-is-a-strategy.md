# HOO is a strategy

Let $(P_{h,i})$ be a [tree of coverings](../trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$,
let $\nu_1$ and $\rho$ be real numbers, and fix a tie-breaking rule for each round and point kernels $\kappa_n$ for
[HOO](hoo.md). For
$n \ge 1$ and a [history](../strategies-and-interaction/history.md) $\eta$ of length $n - 1$, let $(H_n, I_n)(\eta)$ be
the node HOO plays in round $n$ after $\eta$, and $\pi_n(\eta) = \kappa_n(\eta, (H_n, I_n)(\eta))$. Then
$(\pi_n)_{n \ge 1}$ is a [strategy](../strategies-and-interaction/strategy.md).

## Remarks

The source's setting, with regions that are all nonempty, $\nu_1 > 0$ and $0 < \rho < 1$, is a special case, for
tie-breaking rules given in advance; point kernels exist only when every region is nonempty. In the formal statement,
there is a strategy whose kernel of round $n$ maps every history $\eta$ of length $n - 1$ to
$\kappa_n(\eta, (H_n, I_n)(\eta))$, rounds being counted from $0$.

## Proof

The node $(H_n, I_n)(\eta)$ depends on $\eta$ only through its rewards, by finitely many comparisons of B-values, each a
measurable function of the rewards (built from counts, sums, quotients, square roots and logarithms), so
$\eta \mapsto (H_n, I_n)(\eta)$ is measurable with values in the countable set of nodes. Hence $\pi_n$, the composition
of $\kappa_n$ with $\eta \mapsto (\eta, (H_n, I_n)(\eta))$, is a probability kernel from the histories of length $n - 1$
to $\mathcal X$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, "The HOO strategy" (Algorithm 1), with the bandit
  strategies of Section 2.
