# Existence and uniqueness of the ideal free distribution

A population of total density $M>0$ is distributed among $H\ge 1$ patches, with $H$ an integer.
A distribution $p\in\Delta_H$ has $p_i\ge 0$ and $\sum_{i=1}^H p_i=1$.
Patch $i$ pays $V_i(Mp_i)$, where $V_i:[0,\infty)\to\mathbb R$ is continuous and
strictly decreasing. Number the patches so that $r_i=V_i(0)$ satisfy
$r_1\ge\cdots\ge r_H$, breaking ties arbitrarily.

There is exactly one ideal free distribution $p^*$, and it is the unique maximiser on
$\Delta_H$ of the cumulative payoff

$$
\Phi(p)=\sum_{i=1}^H\int_0^{p_i} V_i(Ms)\,ds.
$$

Write $V^*$ for the common payoff of the occupied patches at $p^*$.
The occupied patches are exactly $1,\ldots,k$ for some $1\le k\le H$, with
$r_i>V^*$ precisely when $i\le k$. In particular, a patch with $r_i=V^*$ is empty.
If $k<H$ the cutoff satisfies $r_k>V^*\ge r_{k+1}$; if $k=H$ it satisfies $r_H>V^*$.

## Depends on

- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Probability distributions on a finite set](../../../../Probability/not-yet-classified/is-dist.md)
- [Ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Compactness of the standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Chain rule in one variable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [The IFD is an ESS](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/ifd-is-ess.md)

## Sources

- R. Cressman and V. Křivan, Migration dynamics for the ideal free distribution, Am. Nat. 168 (2006), 384–397, section "The IFD Is an ESS" (p. 386, the definition of the IFD and equal payoffs) and online Appendix A, inequality (A1) (the evolutionary-stability inequality and its proof). Author copy with the appendixes: <https://fix.prf.jcu.cz/~krivan/clanky/CressmanKrivan-AmNat-2006all.pdf>. <https://doi.org/10.1086/506970>
- Original result: S. D. Fretwell and H. L. Lucas, On territorial behavior and other factors influencing habitat distribution in birds, Acta Biotheor. 19 (1969), 16–36. <https://doi.org/10.1007/BF01601953> The definition of the ideal free distribution follows Cressman and Křivan (2006).
- Existence and uniqueness via the maximiser of $\Phi$, including the support criterion with tied empty-patch payoffs, are derived here.
