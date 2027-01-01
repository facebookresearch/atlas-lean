# Total variation and Wasserstein bounds on the bounded Lipschitz metric

There is a universal constant $C > 0$ such that, for all probability measures $\mu$ and $\nu$ on $\mathbb{R}^d$, the [bounded Lipschitz metric](bounded-lipschitz-metric.md) satisfies

$$
d_{\mathrm{BL}}(\mu, \nu) \le C\, \mathrm{TV}(\mu, \nu) \qquad\text{and}\qquad d_{\mathrm{BL}}(\mu, \nu) \le W_1(\mu, \nu),
$$

where $\mathrm{TV}(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$ is the [total variation distance](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md) and $W_1$ the [Wasserstein distance of order $1$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md).

## Remarks

For these tests $C = 2$ works with our TV convention; $C = 1$ does not, as two point masses at distance $2$ show, with $d_{\mathrm{BL}} = 2$ and $\mathrm{TV} = 1$. The source uses both bounds without a constant (Section 3.2, p. 7).

## Depends on

- [Bounded Lipschitz metric](bounded-lipschitz-metric.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Kantorovich–Rubinstein bound for real Lipschitz functions](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/enorm-integral-sub-le-mul-wasserstein-on.md)

## Expansion

The bound by $W_1$ is the Kantorovich–Rubinstein bound for $1$-Lipschitz tests valued in $[-1,1]$, and so integrable. The bound by total variation needs $\bigl|\int f \, d\mu - \int f \, d\nu\bigr| \le C \sup_x |f(x)|\, \mathrm{TV}(\mu, \nu)$ for bounded measurable $f$. Apply [Expectations of bounded test functions differ by at most twice the total variation](../../../../Probability/convergence-of-measures/distances-between-probability-measures/integral-sub-integral-le-two-mul-total-v.md) to both signs after scaling.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Section 3.2, the sentence before Corollary 5, p. 7. <https://par.nsf.gov/servlets/purl/10502932>
