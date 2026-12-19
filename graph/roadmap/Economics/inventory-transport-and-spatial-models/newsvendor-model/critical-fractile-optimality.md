# Critical-fractile optimality in the newsvendor model

Let $D$ be a nonnegative real random variable with finite mean, representing demand.
Write $F(q)=P(D\le q)$ for its distribution function and $F(q^-)=P(D<q)$ for the
left limit. For a real order quantity $q\ge 0$, each unit left over costs $h>0$ and
each unit of unmet demand costs $b>0$. With $x^+=\max(x,0)$, the expected cost is

$$
C(q)=E\big[h(q-D)^+ + b(D-q)^+\big].
$$

Set $p=b/(b+h)$. A positive order $q$ minimizes $C$ over $[0,\infty)$ if and only if
$F(q^-)\le p\le F(q)$. Ordering zero is optimal if and only if $p\le F(0)$.

The optimal orders form a nonempty closed interval containing the lower $p$-quantile
$\inf\{x\in\mathbb R:F(x)\ge p\}$. There is a unique optimal order unless $F$ is
constant at $p$ on an interval of positive length.

## Depends on

- [Period Cost](../bellman-costs-for-inventory-models/period-cost.md)
- [Expected Cost](../bellman-costs-for-inventory-models/expected-cost.md)
- [Quantile function of a real measure](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Convexity and one-sided derivatives of the newsvendor cost](newsvendor-cost-derivatives.md)
- [The interval of quantiles at a fixed level](quantile-interval.md)

## Sources

- R. Levi, R. O. Roundy and D. B. Shmoys, *Provably Near-Optimal Sampling-Based Policies for Stochastic Inventory Control Models*, Mathematics of Operations Research 32 (2007), [§2, p. 824](https://web.mit.edu/retsef/www/publications/refjour/1526-5471-2007-32-04-0821.pdf) (cost, optimality conditions and lower quantile).
- T. Gneiting, *Making and Evaluating Point Forecasts*, Journal of the American Statistical Association 106 (2011), 746–762. Numbering follows [arXiv:0912.0902v2](https://arxiv.org/abs/0912.0902v2): §§2.1–2.2, pp. 10–12, Definition 2.1, and §3.3, Theorem 3.3(c), (25), p. 21, with $I=[0,\infty)$, $\alpha=p$ and $g(x)=(b+h)x$ (all minimizers).
- C. Acerbi and D. Tasche, *On the coherence of expected shortfall*, Journal of Banking & Finance 26 (2002), 1487–1503. Numbering follows [arXiv:cond-mat/0104295v5](https://arxiv.org/abs/cond-mat/0104295v5): Definition 2.1 and (2.2)–(2.3), p. 3 (coincident endpoints and flat portions), and Proposition 4.2, (4.7)–(4.8), p. 10 (minimizer interval for the normalized loss on the real line).
