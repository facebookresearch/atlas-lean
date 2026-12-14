# Rudin–Osher–Fatemi total-variation denoising model

The Rudin–Osher–Fatemi (ROF) model denoises a square-integrable signal or image $f \in L^2(\Omega)$ by minimizing the strictly convex functional $\frac{1}{2}\|u - f\|_{L^2(\Omega)}^2 + \alpha \operatorname{TV}(u; \Omega)$ over $L^2(\Omega) \cap \mathrm{BV}(\Omega)$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded open domain with Lipschitz boundary, let $f \in L^2(\Omega)$, and let $\alpha > 0$. The **Rudin–Osher–Fatemi (ROF) functional** $\mathcal{F}_\alpha(\cdot; f) : L^2(\Omega) \to [0, \infty]$ is defined by

$$
\mathcal{F}_\alpha(u; f) := \frac{1}{2} \int_\Omega |u(x) - f(x)|^2\, dx + \alpha \operatorname{TV}(u; \Omega),
$$

with $\operatorname{TV}(u; \Omega) = +\infty$ for $u \in L^2(\Omega) \setminus \mathrm{BV}(\Omega)$. The ROF denoising problem seeks a minimizer $u_\alpha \in \arg\min_{u \in L^2(\Omega)} \mathcal{F}_\alpha(u; f)$, which is equivalently the proximal map $\operatorname{prox}_{\alpha \operatorname{TV}}(f)$ of the convex lower semicontinuous total-variation seminorm in $L^2(\Omega)$.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)

## Proof depends on

None.

## Sources

- L. I. Rudin, S. Osher, and E. Fatemi, [*Nonlinear total variation based noise removal algorithms*](https://doi.org/10.1016/0167-2789(92)90242-F), Physica D 60(1–4) (1992), 259–268.
- A. Chambolle and P.-L. Lions, [*Image recovery via total variation minimization and related problems*](https://doi.org/10.1007/s002110050258), Numer. Math. 76(2) (1997), 167–188: Section 2.
