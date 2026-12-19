# Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid

The Bourgain–Demeter theorem resolves the $\ell^2$ decoupling conjecture for the compact paraboloid $\mathbb{P}^{d-1} \subset \mathbb{R}^d$, proving $\ell^2(L^p)$ decoupling with subpolynomial loss $\delta^{-\varepsilon}$ up to the critical exponent $2(d+1)/(d-1)$.

Let $d \ge 2$, let $\mathbb{P}^{d-1} \subset \mathbb{R}^d$ be the compact truncated paraboloid

$$\mathbb{P}^{d-1} = \{(\xi', |\xi'|^2) : \xi' \in [-1, 1]^{d-1}\},$$

and for $\delta \in (0, 1/2]$ let $\Theta_\delta$ be a finitely overlapping cover of its $\delta$-neighborhood $\mathcal{N}_\delta(\mathbb{P}^{d-1})$ by caps $\theta$ lying over axis-parallel cubes of side length $\delta^{1/2}$ in $\mathbb{R}^{d-1}$. For $f \in \mathcal{S}(\mathbb{R}^d)$ with $\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\mathbb{P}^{d-1})$, write $f_\theta = \mathcal{F}^{-1}(\mathbf{1}_\theta \widehat{f})$.

Then for every $p \in [2, \infty]$ and every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, p, d} > 0$ independent of $\delta$ such that every such $f$ satisfies

$$\|f\|_{L^p(\mathbb{R}^d)} \le C_{\varepsilon, p, d} \delta^{-\varepsilon} \Bigl( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \Bigr)^{1/2} \qquad \text{for } 2 \le p \le \frac{2(d+1)}{d-1},$$

and in the supercritical range $p > \frac{2(d+1)}{d-1}$,

$$\|f\|_{L^p(\mathbb{R}^d)} \le C_{\varepsilon, p, d} \delta^{-\frac{d-1}{4} + \frac{d+1}{2p} - \varepsilon} \Bigl( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \Bigr)^{1/2}.$$

The same inequalities hold for every compact smooth hypersurface in $\mathbb{R}^d$ with strictly positive definite second fundamental form (in particular the sphere $\mathbb{S}^{d-1}$), with $\Theta_\delta$ a finitely overlapping cover of its $\delta$-neighborhood by caps of diameter comparable to $\delta^{1/2}$.

## Depends on

- [Frequency caps for the truncated paraboloid](paraboloid-frequency-caps.md)
- [The decoupled $L^p$ norm for paraboloid frequency caps](paraboloid-decoupled-lp-norm.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bennett–Carbery–Tao multilinear Fourier restriction theorem](../oscillatory-integrals-and-restriction/bennett-carbery-tao-multilinear-restriction.md)
- [Littlewood–Paley dyadic projections and square function](../oscillatory-integrals-and-restriction/littlewood-paley-projections.md)
- [Comparison of the decoupled and ordinary $L^2$ norms](paraboloid-decoupled-l2-comparison.md)
- [Parabolic rescaling of a paraboloid decoupling estimate](paraboloid-parabolic-rescaling.md)
- [Multilinear restriction for Fourier support near transverse paraboloid caps](paraboloid-multilinear-restriction-input.md)
- [Interpolation estimates for a multilinear product and its cap square functions](paraboloid-multilinear-product-interpolation.md)

## Expansion

Decompose the Bourgain–Demeter proof into: (1) parabolic rescaling invariance relating decoupling at scale $\delta$ to scale $\delta / \sigma^2$ inside a $\sigma$-cap, (2) the Bourgain–Guth broad-narrow induction reducing linear decoupling to $d$-linear decoupling plus lower-dimensional paraboloids, (3) localized $L^2$ orthogonality on balls of radius $\delta^{-1/2}$ combined with Bennett–Carbery–Tao multilinear restriction, and (4) multiscale ball inflation with Hölder's inequality closing the bootstrap at $p = 2(d+1)/(d-1)$.

- Define $N$-tubes and separated collections of $N$-tubes (Bourgain–Demeter, Section 3, Definition 3.1).
- Define $N$-functions (Bourgain–Demeter, Section 3, Definition 3.2).

## Sources

- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, Theorem 1.1, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
