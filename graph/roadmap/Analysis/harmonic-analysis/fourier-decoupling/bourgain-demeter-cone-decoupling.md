# Bourgain–Demeter $\ell^2$ decoupling theorem for the light cone

For the truncated light cone $\Gamma^{d-1} \subset \mathbb{R}^d$ ($d \ge 3$), $\ell^2(L^p)$ decoupling over angular $\delta^{1/2}$-sectors holds with loss at most $\delta^{-\varepsilon}$ for all $2 \le p \le 2d/(d-2)$.

Let $d \ge 3$, let $\Gamma^{d-1} \subset \mathbb{R}^d$ be the truncated light cone

$$\Gamma^{d-1} = \{(\xi', |\xi'|) : \xi' \in \mathbb{R}^{d-1},\ 1 \le |\xi'| \le 2\},$$

and for $\delta \in (0, 1/2]$ let $\Theta_\delta$ be the partition of its $\delta$-neighborhood $\mathcal{N}_\delta(\Gamma^{d-1})$ into angular sectors $\theta$ of angular aperture $\delta^{1/2}$ (slabs of dimensions roughly $1 \times \delta^{1/2} \times \dots \times \delta^{1/2} \times \delta$). For $f \in \mathcal{S}(\mathbb{R}^d)$ with $\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\Gamma^{d-1})$, write $f_\theta = \mathcal{F}^{-1}(\mathbf{1}_\theta \widehat{f})$.

Then for every $p \in [2, \infty]$ and every $\varepsilon > 0$ there exists $C_{\varepsilon, p, d} > 0$ independent of $\delta$ such that every such $f$ satisfies

$$\|f\|_{L^p(\mathbb{R}^d)} \le C_{\varepsilon, p, d} \delta^{-\varepsilon} \Bigl( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \Bigr)^{1/2} \qquad \text{for } 2 \le p \le \frac{2d}{d-2},$$

and in the supercritical range $p > \frac{2d}{d-2}$,

$$\|f\|_{L^p(\mathbb{R}^d)} \le C_{\varepsilon, p, d} \delta^{-\frac{d-2}{4} + \frac{d}{2p} - \varepsilon} \Bigl( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \Bigr)^{1/2}.$$

## Depends on

None.

## Proof depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)

## Expansion

Complete the Pramanik–Seeger reduction to decoupling for the $(d-2)$-dimensional paraboloid. (1) Establish the flat-cylinder approximation for cone slabs of radial thickness $\sigma$ in general dimension, with a uniform neighborhood error and an explicit angular range. The [projected-parabola estimate](cone-sector-parabola-approximation.md) treats a normalized sector in ambient dimension three. (2) Establish the general cylindrical decoupling lift via Minkowski’s integral inequality. The [one-step sector estimate](cone-sector-one-step-decoupling.md) gives the three-dimensional application of planar decoupling, not a general cylinder lemma. (3) Establish the Lorentz-rescaling comparison and the iteration $\delta\mapsto\delta^{1/2}$, or give a source-backed replacement for that part of the reduction. The [three-dimensional iteration](cone-sector-angular-iteration.md) instead refines the aperture at fixed radial thickness; recombining the radial slices yields the [critical local extension estimate in dimension three](cone-3d-critical-local-decoupling.md). To use this route for the stated theorem, account for the passage to the Fourier-neighborhood formulation, the other exponents, and the extension to higher dimensions.

## Sources

- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, Theorem 1.2, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
