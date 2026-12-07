# Transportation-cost inequality from a coupling matrix

Combining the CCKR Gaussian concentration bound with Bobkov–Götze duality yields a $W_1$-transportation-cost inequality with respect to any weighted Hamming metric $d_\alpha$, extending Marton's $T_1$ inequality to dependent laws with a coupling matrix $D$.

Let $\mu$ be a probability measure on $\mathcal{X}^n$ admitting an upper-triangular coupling matrix $D = (D_{ij})_{1 \le i, j \le n}$ with finite $\ell^2$-operator norm $\|D\|_2$. For any nonnegative weight vector $\alpha = (\alpha_1, \dots, \alpha_n) \in [0, \infty)^n$, define the weighted Hamming metric $d_\alpha(x, y) = \sum_{i=1}^n \alpha_i \mathbf{1}_{\{x_i \neq y_i\}}$ on $\mathcal{X}^n$, and let $W_{1, d_\alpha}(\nu, \mu)$ be the $L^1$-Wasserstein distance between probability measures $\nu$ and $\mu$ with respect to $d_\alpha$.

**Weighted transportation-cost inequality.** For every probability measure $\nu \ll \mu$ on $\mathcal{X}^n$,

$$
W_{1, d_\alpha}(\nu, \mu) \le \|D \alpha\|_2 \sqrt{\frac{1}{2}\,D_{\mathrm{KL}}(\nu \,\|\, \mu)}.
$$

By the Bobkov–Götze duality theorem (Theorem 1.3), this weighted $T_1$ inequality is equivalent to the sub-Gaussian Laplace-transform bound

$$
\mathbb{E}_\mu\!\left[e^{\lambda (f - \mathbb{E}_\mu[f])}\right] \le \exp\!\left(\frac{\lambda^2}{8}\,\|D \alpha\|_2^2\right) \qquad (\lambda \in \mathbb{R})
$$

holding for every $d_\alpha$-1-Lipschitz observable $f$.

**Unweighted Hamming specialization.** Setting $\alpha_i = 1$ for every $i \in \{1, \dots, n\}$ gives the Hamming-distance bound

$$
W_{1, d_H}(\nu, \mu) \le \|D\|_2 \sqrt{\frac{n}{2}\,D_{\mathrm{KL}}(\nu \,\|\, \mu)},
$$

where $d_H(x, y) = \sum_{i=1}^n \mathbf{1}_{\{x_i \neq y_i\}}$, recovering Marton's constant $\sqrt{\frac{n}{2} D_{\mathrm{KL}}(\nu \,\|\, \mu)}$ for product measures ($D = I_n$).

## Depends on

- [Chazottes–Collet–Külske–Redig Gaussian concentration inequality](chazottes-collet-kulske-redig-gaussian-concentration.md)
- [Talagrand's inequality bounds $W_1$](../transport-cost-inequalities/wasserstein-one-sq-le.md)

## Proof depends on

- [Chazottes–Collet–Külske–Redig Gaussian concentration inequality](chazottes-collet-kulske-redig-gaussian-concentration.md)
- [Talagrand's inequality bounds $W_1$](../transport-cost-inequalities/wasserstein-one-sq-le.md)

## Sources

- S. G. Bobkov and F. Götze, *Exponential integrability and transportation cost related to logarithmic Sobolev inequalities*, J. Funct. Anal. 163(1) (1999), 1–28, Theorem 1.3, [DOI](https://doi.org/10.1006/jfan.1998.3326).
- J.-R. Chazottes, P. Collet, C. Külske, and F. Redig, *Concentration inequalities for random fields via coupling*, Probab. Theory Relat. Fields 137(1–2) (2007), 201–225, Section 3, [Springer](https://doi.org/10.1007/s00440-006-0026-1).
- K. Marton, *Bounding $\bar{d}$-distance by informational divergence: a method to prove measure concentration*, Ann. Probab. 24(2) (1996), 857–869, [Project Euclid](https://doi.org/10.1214/aop/1039639365).
- K. Marton, *Measure concentration for Euclidean distance in the case of dependent random variables*, Ann. Probab. 32(3B) (2004), 2526–2555, [Project Euclid](https://doi.org/10.1214/009117904000000063).
