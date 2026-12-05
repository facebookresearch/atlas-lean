# Bourgain–Demeter–Guth $\ell^2$ decoupling for the moment curve

The $\ell^2$ decoupling theorem for the $k$-dimensional moment curve $\gamma_k(t) = (t, t^2, \dots, t^k)$ achieves subpolynomial loss $\delta^{-\varepsilon}$ all the way up to the critical exponent $p = k(k+1)$.

Let $k \ge 2$ be an integer and let $\gamma_k : [0, 1] \to \mathbb{R}^k$ be the compact moment curve $\gamma_k(t) = (t, t^2, \dots, t^k)$. For $\delta \in (0, 1/2]$, partition $[0, 1]$ into subintervals of length $\delta^{1/k}$ and let $\Theta_\delta$ be the corresponding anisotropic cap decomposition of the $\delta$-neighborhood $\mathcal{N}_\delta(\gamma_k)$ (where each cap $\theta \in \Theta_\delta$ has thickness $\delta^{j/k}$ along the $j$-th derivative direction $\gamma_k^{(j)}$).

Then for every $2 \le p \le k(k+1)$ and every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, k, p} > 0$ independent of $\delta$ such that

$$D_p(\mathcal{N}_\delta(\gamma_k), \Theta_\delta) \le C_{\varepsilon, k, p} \delta^{-\varepsilon},$$

meaning that every $f \in \mathcal{S}(\mathbb{R}^k)$ with $\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\gamma_k)$ satisfies

$$\|f\|_{L^p(\mathbb{R}^k)} \le C_{\varepsilon, k, p} \delta^{-\varepsilon} \left( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^k)}^2 \right)^{1/2}.$$

For $k = 2$, $\gamma_2(t) = (t, t^2)$ is the parabola in $\mathbb{R}^2$ and the critical exponent is $k(k+1) = 6$, recovering 2D paraboloid decoupling.

## Depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bennett–Carbery–Tao multilinear Fourier restriction theorem](../oscillatory-integrals-and-restriction/bennett-carbery-tao-multilinear-restriction.md)

## Expansion

Decompose the Bourgain–Demeter–Guth proof into: (1) affine rescaling invariance of $\gamma_k$ on subintervals of $[0, 1]$, (2) multilinear Kakeya and Brascamp–Lieb inequalities for transversal $k$-tuples of arcs of $\gamma_k$, (3) induction on dimension $k$ handling narrow tuples via lower-degree moment curves, and (4) multiscale ball inflation closing at $p = k(k+1)$.

## Remarks

Applying moment-curve decoupling at scale $\delta = X^{-k}$ with $p = 2s$ to the Weyl sum $\sum_{n=1}^X e^{2\pi i (n \alpha_1 + \dots + n^k \alpha_k)}$ directly proves [Vinogradov's mean value theorem](../../../NumberTheory/exponential-sums/vinogradov-s-mean-value-theorem/vinogradov-mean-value.md) for [The Vinogradov mean value count](../../../NumberTheory/exponential-sums/vinogradov-s-mean-value-theorem/j.md).

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Theorem 1.1 and Corollary 1.2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
