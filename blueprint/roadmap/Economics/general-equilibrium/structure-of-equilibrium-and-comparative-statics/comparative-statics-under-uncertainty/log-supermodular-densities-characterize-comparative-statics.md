# Log-supermodular densities characterize comparative statics under uncertainty

In the [stochastic monotone comparative statics problem](stochastic-monotone-comparative-statics-problem.md), let $f : S \times \Theta \to \mathbb{R}$ be nonnegative, bounded and measurable, with each $f(\cdot\,;\theta)$ $\mu$-integrable (footnote 7 of the source assumes the integrability that its integrals need), and suppose that $n \ge 2$ if $m \ge 2$, where $n$ and $m$ are the numbers of coordinates of $X$ and of $S$.

**Theorem.** The following are equivalent:

1. (MCS) holds for every bounded measurable $u : X \times S \to \mathbb{R}_+$ that is log-supermodular $\mu$-almost everywhere;
2. $f$ is log-supermodular in $(s, \theta)$ $\mu$-almost everywhere.

For a density with support independent of $\theta$, log-supermodularity in $(s, \theta)$ is the monotone likelihood ratio order.

## Depends on

- [Stochastic monotone comparative statics problem](stochastic-monotone-comparative-statics-problem.md)

## Proof sketch

Sufficiency rests on the preservation of log-supermodularity under integration (Ahlswede and Daykin; Karlin and Rinott): products of log-supermodular functions are log-supermodular, so $U$ is log-supermodular in $(x, \theta)$, which gives (MCS). Necessity uses test payoffs: when $X = S$, the indicators $u(x, s) = \mathbf 1_{B_\varepsilon(x)}(s)$ of small boxes around $x$ are log-supermodular, because the boxes are sublattices nondecreasing in $x$, and as $\varepsilon \to 0$ they recover $f$. A proof page needs pages for the preservation of log-supermodularity under integration and for the characterization of (MCS) by quasi-supermodularity and single crossing on which the source's Lemmas 1–4 rest.

## Sources

- S. Athey, "Monotone comparative statics under uncertainty", *The Quarterly Journal of Economics* 117(1):187–223, 2002, <https://doi.org/10.1162/003355302753399481>: Section II.A (the problem and (MCS), footnotes 6–8, Definitions 1–3), Section II.C (Lemmas 1–4, footnotes 17–19, Theorem 1).
