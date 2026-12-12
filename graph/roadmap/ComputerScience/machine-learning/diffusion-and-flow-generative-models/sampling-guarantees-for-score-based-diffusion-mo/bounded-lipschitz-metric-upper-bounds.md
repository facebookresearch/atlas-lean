# Total variation and Wasserstein bounds on the bounded Lipschitz metric

For probability measures $\mu$ and $\nu$ on $\mathbb{R}^d$, the [bounded Lipschitz metric](bounded-lipschitz-metric.md) satisfies

$$
d_{\mathrm{BL}}(\mu, \nu) \le 2\, \mathrm{TV}(\mu, \nu) \qquad\text{and}\qquad d_{\mathrm{BL}}(\mu, \nu) \le W_1(\mu, \nu),
$$

where $\mathrm{TV}(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$ is the [total variation distance](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md) and $W_1$ the [Wasserstein distance of order $1$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md).

## Remarks

The source's claims beyond the statement above. The source states: "Observing that both the TV and $W_1$ metrics are upper bounds for the bounded Lipschitz metric $d_{\mathrm{BL}}(\mu, \nu) := \sup\{\int f \, d\mu - \int f \, d\nu \mid f \colon \mathbb{R}^d \to [-1, 1] \text{ is 1-Lipschitz}\}$, we immediately obtain the following corollary" (Section 3.2, p. 7). With the total variation distance $\sup_B |\mu(B) - \nu(B)|$ of this graph, the bound by total variation holds with the factor $2$ stated above.

## Depends on

- [Bounded Lipschitz metric](bounded-lipschitz-metric.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Kantorovich–Rubinstein bound for real Lipschitz functions](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/enorm-integral-sub-le-mul-wasserstein-on.md)

## Expansion

The bound by $W_1$ is the Kantorovich–Rubinstein bound for $1$-Lipschitz $f$, which are bounded and so integrable. The bound by total variation needs $\bigl|\int f \, d\mu - \int f \, d\nu\bigr| \le 2 \sup_x |f(x)|\, \mathrm{TV}(\mu, \nu)$ for bounded measurable $f$, which the graph does not state; a good expansion adds a page for it.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Section 3.2, the sentence before Corollary 5, p. 7. <https://par.nsf.gov/servlets/purl/10502932>
