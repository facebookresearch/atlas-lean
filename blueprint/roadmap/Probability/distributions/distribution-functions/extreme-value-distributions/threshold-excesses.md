# Block maxima or threshold excesses?

Let $X$ have real CDF $F$. At any threshold $u$ with $F(u)<1$, the **excess** is $X-u$ conditional on $X>u$. Its CDF is zero for $y<0$ and, for $y\ge0$, is exactly

$$
F_u(y)=\Pr(X-u\le y\mid X>u)=\frac{F(u+y)-F(u)}{1-F(u)}.
$$

## Exact law or model?

The [generalized Pareto family](threshold-gpd.md) is a separate object. The conditional CDF above is an identity, including when the parent has an atom at $u$; agreement with a GPD at a chosen threshold does not follow from conditioning alone.

## One record, two sampling rules

Suppose two blocks of equal length contain $(2,8,9)$ and $(1,4,5)$. Block maxima retain **9 and 5**: one observation per block, including the second. With threshold $u=6$, the exceeding observations are 8 and 9; the excesses are **2 and 3**. Neither comes from the second block. The [two extraction lists](threshold-scan.md) specify which values to retain from complete blocks, including ties. A histogram of those two excesses cannot tell us how often $X>6$ without the original observation count.

Why do the models share a shape but not a CDF? Under IID sampling, suppose $F$ belongs to the [maximum domain of attraction](gev-types.md) of a GEV with shape $\xi$ and write $x_F=\sup\{t:F(t)<1\}$, possibly $+\infty$. As $u$ approaches $x_F$ from below there is a threshold-dependent scale $\beta(u)>0$ for which the GPD approximates $F_u$: the supremum of the absolute CDF error over $0\le y<x_F-u$ tends to zero. Large blocks motivate a GEV for **one maximum**; high thresholds motivate a GPD for **an amount above the threshold, given it was crossed**. Neither limit selects a good finite block size or threshold for a particular record.

Under the rate-one exponential model the distinction is visible without fitting anything. For $u,y\ge0$, the exact conditional tail is $e^{-(u+y)}/e^{-u}=e^{-y}$: the excess has the GPD with $\xi=0$ and $\beta=1$ at **every** such threshold. This is the zero-shape case of [exact threshold stability](threshold-stability.md). In contrast, the maximum of two observations has CDF $1/4$ at $\log 2$, not the Gumbel approximation $e^{-1}$.

## What a return level assumes

Fix a block length and assume independent observations from an unchanging common distribution, nonoverlapping blocks, and a tail in the proposed domain of attraction. Assume also that the block size (or threshold) makes the approximation credible at the probability of interest. For $T>1$, take the [generalized inverse quantile](../quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of the block CDF $B$ at $1-1/T$. When $B$ is continuous on the whole real line, [quantile inversion](../quantile-function-and-inverse-transform-sampling/cdf-cdf-quantile-eq-of-continuous.md) gives exceedance probability $1/T$. Strict increase wherever $0<B<1$ also makes this solution unique. For independent blocks the probability of at least one exceedance in $k$ blocks is $1-(1-1/T)^k$, not a promise of one exceedance every $T$ blocks. For example, with $T=k=10$ it is about $0.6513$.

For the [GEV return-level calculation](gev-return-level.md), the zero-shape branch uses the [quantile](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-quantile.md) at $1-1/T$. For a threshold model, first restore the crossing probability $p_u=1-F(u)$: for $y\ge0$, $\Pr(X>u+y)=p_u[1-F_u(y)]$. Replacing $F_u$ by a fitted GPD and then using the [maximum law](iid-maximum.md) for a block of $n$ observations are two separate steps, as the [exact block-tail identity](threshold-to-block.md) shows. Clustering breaks the IID product; changing conditions can change $p_u$ or the tail itself. A fitted return level is therefore a model-dependent extrapolation, not a property certified by the observed maxima or excesses.

## Depends on

- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Proof depends on

None.

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13 (the exact excess law)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24)
- [QRM Tutorial, *Extreme value theory*, Theorem 5.15 (the high-threshold approximation)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=26)
- [QRM Tutorial, *Extreme value theory*, §5.1.4 (return levels)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=18)
- [QRM Tutorial, *Extreme value theory*, §5.2.1, Example 5.14, parts 1–2: exact exponential and GPD excess laws](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=25)
- [QRM Tutorial, *Extreme value theory*, §5.1.4, Remark 5.10: the block-size trade-off](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=17)
