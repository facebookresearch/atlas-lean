# The $\ell^2$ decoupling constant for a frequency neighborhood

The `$\ell^2(L^p)$` decoupling constant `$D_p(\mathcal{N}_\delta(\mathcal{M}), \Theta_\delta)$` is the infimum of positive constants in the `$\ell^2(L^p)$` inequality between a function Fourier-supported near the truncated paraboloid and its pieces on a finite, hence finitely overlapping, cover by canonical caps `$\theta \in \Theta_\delta$`.

Let `$d \ge 2$`, `$\delta \in (0, 1/2]$`, and `$p \in [2, \infty]$`. Let `$\mathcal{M} \subset \mathbb{R}^d$` be the truncated paraboloid `$\{(\xi, |\xi|^2) : \xi \in [-1/2, 1/2]^{d-1}\}$`, let `$\mathcal{N}_\delta(\mathcal{M}) \subset \mathbb{R}^d$` be its open Euclidean `$\delta$`-neighborhood, and let `$\Theta_\delta$` be a finite, hence finitely overlapping, cover of `$\mathcal{N}_\delta(\mathcal{M})$` by measurable caps `$\theta$`, each the part of `$\mathcal{N}_\delta(\mathcal{M})$` lying above a closed axis-parallel cube of side `$\delta^{1/2}$` in `$\mathbb{R}^{d-1}$`.

For any complex-valued Schwartz function `$f \in \mathcal{S}(\mathbb{R}^d)$` with `$\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\mathcal{M})$`, write `$f_\theta = \mathcal{F}^{-1}(\mathbf{1}_\theta \widehat{f})$` for its Fourier restriction to `$\theta$`. Here support means closed support, and the Fourier convention is `$\widehat f(\xi)=\int_{\mathbb R^d}e^{-2\pi i\langle x,\xi\rangle}f(x)\,dx$`. The `$\ell^2(L^p)$` decoupling constant `$D_p(\mathcal{N}_\delta(\mathcal{M}), \Theta_\delta)$` is the infimum of all real numbers `$D > 0$` such that

$$\|f\|_{L^p(\mathbb{R}^d)} \le D \left( \sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2 \right)^{1/2}$$

holds for every `$f \in \mathcal{S}(\mathbb{R}^d)$` with `$\mathrm{supp}(\widehat{f}) \subseteq \mathcal{N}_\delta(\mathcal{M})$`. All norms use Lebesgue measure and take extended nonnegative values, including the endpoint `$p=\infty$`; the infimum also takes extended nonnegative values and is `$+\infty$` if there is no admissible positive real constant.

## Expansion

Statement prerequisites:

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, §1 and Remark 5.2, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
