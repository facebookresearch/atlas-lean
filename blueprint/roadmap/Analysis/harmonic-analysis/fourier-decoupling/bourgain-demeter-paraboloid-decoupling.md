# Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid

The Bourgain–Demeter theorem resolves the $\ell^2$ decoupling conjecture for the compact paraboloid $\mathbb{P}^{d-1} \subset \mathbb{R}^d$, proving subpolynomial decoupling constants $\delta^{-\varepsilon}$ up to the critical exponent $2(d+1)/(d-1)$.

Let $d \ge 2$, let $\mathbb{P}^{d-1} \subset \mathbb{R}^d$ be the compact truncated paraboloid

$$\mathbb{P}^{d-1} = \{(\xi', |\xi'|^2) : \xi' \in [-1, 1]^{d-1}\},$$

and for $\delta \in (0, 1/2]$ let $\Theta_\delta$ be the partition of its $\delta$-neighborhood $\mathcal{N}_\delta(\mathbb{P}^{d-1})$ into $\delta^{1/2}$-caps $\theta$ lying over axis-parallel cubes of side length $\delta^{1/2}$ in $[-1, 1]^{d-1}$.

Then for every $p \in [2, \infty]$ and every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, p, d} > 0$ independent of $\delta$ such that

$$D_p(\mathcal{N}_\delta(\mathbb{P}^{d-1}), \Theta_\delta) \le C_{\varepsilon, p, d} \delta^{-\varepsilon} \qquad \text{for } 2 \le p \le \frac{2(d+1)}{d-1},$$

and in the supercritical range $p > \frac{2(d+1)}{d-1}$,

$$D_p(\mathcal{N}_\delta(\mathbb{P}^{d-1}), \Theta_\delta) \le C_{\varepsilon, p, d} \delta^{-\frac{d-1}{4} + \frac{d+1}{2p} - \varepsilon}.$$

The same bounds hold for every compact smooth hypersurface in $\mathbb{R}^d$ with strictly positive definite second fundamental form (in particular the sphere $\mathbb{S}^{d-1}$).

## Depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bennett–Carbery–Tao multilinear Fourier restriction theorem](../oscillatory-integrals-and-restriction/bennett-carbery-tao-multilinear-restriction.md)
- [Littlewood–Paley dyadic projections and square function](../oscillatory-integrals-and-restriction/littlewood-paley-projections.md)

## Expansion

Decompose the Bourgain–Demeter proof into: (1) parabolic rescaling invariance relating decoupling at scale $\delta$ to scale $\delta / \sigma^2$ inside a $\sigma$-cap, (2) the Bourgain–Guth broad-narrow induction reducing linear decoupling to $d$-linear decoupling plus lower-dimensional paraboloids, (3) localized $L^2$ orthogonality on balls of radius $\delta^{-1/2}$ combined with Bennett–Carbery–Tao multilinear restriction, and (4) multiscale ball inflation with Hölder's inequality closing the bootstrap at $p = 2(d+1)/(d-1)$.

## Sources

- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, Theorem 1.1, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
