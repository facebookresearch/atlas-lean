# Log-supermodular densities characterize comparative statics under uncertainty

In the [stochastic monotone comparative statics problem](stochastic-monotone-comparative-statics-problem.md), let $f : S \times \Theta \to \mathbb{R}$ be nonnegative, bounded and measurable, with each $f(\cdot\,;\theta)$ $\mu$-integrable (footnote 7 of the source assumes the integrability that its integrals need), and suppose that $n \ge 2$ if $m \ge 2$, where $n$ and $m$ are the numbers of coordinates of $X$ and of $S$.

A nonnegative function $h$ on a product of subsets of the real line is *log-supermodular* if, for every pair $y,y'$ in its domain,

$$h(y\vee y')h(y\wedge y')\ge h(y)h(y').$$

Here joins and meets are coordinatewise. For nonnegative $f$, log-supermodularity in $(s,\theta)$ $\mu$-almost everywhere means that for each $\theta,\theta'\in\Theta$,

$$f(s\vee s';\max(\theta,\theta'))f(s\wedge s';\min(\theta,\theta'))\ge f(s;\theta)f(s';\theta')$$

for $(\mu\otimes\mu)$-almost every $(s,s')\in S\times S$. For a nonnegative utility $u:X\times S\to\mathbb R$, log-supermodularity $\mu$-almost everywhere means that for each $x,x'\in X$,

$$u(x\vee x',s\vee s')u(x\wedge x',s\wedge s')\ge u(x,s)u(x',s')$$

for $(\mu\otimes\mu)$-almost every $(s,s')\in S\times S$.

**Theorem.** The following are equivalent:

1. (MCS) holds for every bounded measurable $u : X \times S \to \mathbb{R}_+$ that is log-supermodular $\mu$-almost everywhere;
2. $f$ is log-supermodular in $(s, \theta)$ $\mu$-almost everywhere.

For a density with support independent of $\theta$, log-supermodularity in $(s, \theta)$ is the monotone likelihood ratio order.

## Depends on

- [Stochastic monotone comparative statics problem](stochastic-monotone-comparative-statics-problem.md)

## Proof sketch

Sufficiency rests on the preservation of log-supermodularity under integration (Ahlswede and Daykin; Karlin and Rinott): products of log-supermodular functions are log-supermodular, so $U$ is log-supermodular in $(x, \theta)$, which gives (MCS). Necessity uses test payoffs: when $X = S$, the indicators $u(x, s) = \mathbf 1_{B_\varepsilon(x)}(s)$ of small boxes around $x$ are log-supermodular, because the boxes are sublattices nondecreasing in $x$, and as $\varepsilon \to 0$ they recover $f$.

## Sources

- S. Athey, "Monotone comparative statics under uncertainty", *The Quarterly Journal of Economics* 117(1):187–223, 2002, <https://doi.org/10.1162/003355302753399481>: Section II.A (the problem and (MCS), footnotes 6–8, Definitions 1–3), Section II.C (Lemmas 1–4, footnotes 17–19, Theorem 1).
