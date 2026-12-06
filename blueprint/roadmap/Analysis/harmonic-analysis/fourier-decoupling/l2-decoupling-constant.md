# The $\ell^2$ decoupling constant for a frequency neighborhood

The $\ell^2(L^p)$ decoupling constant $D_p(\mathcal{N}_\delta(\mathcal{M}), \Theta_\delta)$ measures the $L^p$ gain from decomposing a function Fourier-supported near the paraboloid into canonical frequency caps $\theta \in \Theta_\delta$.

Let $d \ge 2$, $\delta \in (0, 1/2]$, and $p \in [2, \infty]$. Let $\mathcal{M} \subset \mathbb{R}^d$ be the compact paraboloid $\{(\xi, |\xi|^2) : \xi \in [0, 1]^{d-1}\}$, let $\mathcal{N}_\delta(\mathcal{M}) \subset \mathbb{R}^d$ be its $\delta$-neighborhood, and let $\Theta_\delta$ be its cap cover: the partition of $\mathcal{N}_\delta(\mathcal{M})$ into the caps $\theta$ lying above the cubes of side $\delta^{1/2}$ of a partition of $[0, 1]^{d-1}$.

For any Schwartz function $f \in \mathcal{S}(\mathbb{R}^d)$ with $\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\mathcal{M})$, write $f_\theta = \mathcal{F}^{-1}(\mathbf{1}_\theta \widehat{f})$ so that $f = \sum_{\theta \in \Theta_\delta} f_\theta$. The $\ell^2(L^p)$ decoupling constant $D_p(\mathcal{N}_\delta(\mathcal{M}), \Theta_\delta)$ is the infimum of all real numbers $D > 0$ such that

$$\|f\|_{L^p(\mathbb{R}^d)} \le D \left( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \right)^{1/2}$$

holds for every $f \in \mathcal{S}(\mathbb{R}^d)$ with $\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\mathcal{M})$.

## Depends on

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Proof depends on

None.

## Expansion

Derived here, not stated in the source (Bourgain and Demeter define the constant only for the paraboloid's $\delta$-neighborhood and its cap cover):

- The same definition makes sense for any compact smooth submanifold $\mathcal{M}$, any $\delta$-neighborhood (Euclidean or anisotropic) and any finite partition $\Theta_\delta$ into measurable caps, such as angular $\delta^{1/2}$-sectors for the cone or $\delta^{1/k}$-arcs for the moment curve.
- By Plancherel's theorem $D_2 = 1$, and Cauchy–Schwarz gives the trivial upper bound $D_p \le |\Theta_\delta|^{1/2}$.

## Sources

- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, §1, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
