# Bourgain–Demeter $\ell^2$ decoupling theorem for the light cone

For the truncated light cone $\Gamma^{d-1} \subset \mathbb{R}^d$ ($d \ge 3$), $\ell^2(L^p)$ decoupling over angular $\delta^{1/2}$-sectors holds with loss at most $\delta^{-\varepsilon}$ for all $2 \le p \le 2d/(d-2)$.

Let $d \ge 3$, let $\Gamma^{d-1} \subset \mathbb{R}^d$ be the truncated light cone

$$\Gamma^{d-1} = \{(\xi', |\xi'|) : \xi' \in \mathbb{R}^{d-1},\ 1 \le |\xi'| \le 2\},$$

and for $\delta \in (0, 1/2]$ let $\Theta_\delta$ be the partition of its $\delta$-neighborhood $\mathcal{N}_\delta(\Gamma^{d-1})$ into angular sectors $\theta$ of angular aperture $\delta^{1/2}$ (slabs of dimensions roughly $1 \times \delta^{1/2} \times \dots \times \delta^{1/2} \times \delta$). For $f \in \mathcal{S}(\mathbb{R}^d)$ with $\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\Gamma^{d-1})$, write $f_\theta = \mathcal{F}^{-1}(\mathbf{1}_\theta \widehat{f})$.

Then for every $p \in [2, \infty]$ and every $\varepsilon > 0$ there exists $C_{\varepsilon, p, d} > 0$ independent of $\delta$ such that every such $f$ satisfies

$$\|f\|_{L^p(\mathbb{R}^d)} \le C_{\varepsilon, p, d} \delta^{-\varepsilon} \Bigl( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \Bigr)^{1/2} \qquad \text{for } 2 \le p \le \frac{2d}{d-2},$$

and in the supercritical range $p > \frac{2d}{d-2}$,

$$\|f\|_{L^p(\mathbb{R}^d)} \le C_{\varepsilon, p, d} \delta^{-\frac{d-2}{4} + \frac{d}{2p} - \varepsilon} \Bigl( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \Bigr)^{1/2}.$$

Because the cone has $d-2$ nonvanishing principal curvatures and one flat radial ruling, its critical decoupling exponent $2d/(d-2)$ matches that of the $(d-2)$-dimensional paraboloid $\mathbb{P}^{d-2} \subset \mathbb{R}^{d-1}$.

## Depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)

## Expansion

Implement the Pramanik–Seeger multiscale induction reducing $\Gamma^{d-1}$ decoupling to decoupling for the $(d-2)$-dimensional paraboloid $\mathbb{P}^{d-2} \subset \mathbb{R}^{d-1}$: (1) flat-cylinder approximation of a thin slab of $\Gamma^{d-1}$ of radial thickness $\sigma$ by a cylinder over $\mathbb{P}^{d-2}$, (2) cylindrical decoupling lifted via Minkowski's integral inequality, and (3) Lorentz-rescaling iteration over scales $\delta \mapsto \delta^{1/2}$.

## Remarks

Cone decoupling yields sharp frequency-localized local smoothing estimates for the wave equation; compare [Euclidean half-wave local smoothing](../fourier-transform/restriction-and-smoothing/euclidean-half-wave-local-smoothing.md).

## Sources

- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, Theorem 1.2, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
