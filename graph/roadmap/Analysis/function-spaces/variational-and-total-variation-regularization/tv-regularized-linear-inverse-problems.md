# Total-variation regularization for linear inverse problems

For a bounded linear forward operator $A : L^q(\Omega) \to Y$ ($1 \le q \le d/(d-1)$, covering $q = 2$ for $d \le 2$) not annihilating constants ($A \mathbf{1}_\Omega \ne 0$), total-variation regularization $\min \frac{1}{2}\|A u - y^\delta\|_Y^2 + \alpha \operatorname{TV}(u; \Omega)$ is well-posed on $\mathrm{BV}(\Omega)$ and attains an $O(\delta)$ Bregman-distance rate under a range source condition.

**Theorem (Acar–Vogel, 1994; Burger–Osher, 2004).** Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, let $1 \le q \le d/(d-1)$ (any $1 \le q < \infty$ when $d = 1$; in particular $q = 2$ is admissible whenever $d \in \{1, 2\}$), let $Y$ be a real Hilbert space, and let $A : L^q(\Omega) \to Y$ be a bounded linear operator satisfying $A \mathbf{1}_\Omega \ne 0$.

1. **Coercivity and well-posedness:** For every $\alpha > 0$ and $y^\delta \in Y$, the functional $J_\alpha(u; y^\delta) = \frac{1}{2}\|A u - y^\delta\|_Y^2 + \alpha \operatorname{TV}(u; \Omega)$ is well-defined on $\mathrm{BV}(\Omega)$ (via the continuous embedding $\mathrm{BV}(\Omega) \hookrightarrow L^q(\Omega)$), has weakly-$*$ $\mathrm{BV}$-compact sublevel sets, admits a global minimizer $u_\alpha^\delta \in \mathrm{BV}(\Omega)$ (unique if $A$ is injective), and satisfies weak-$*$ $\mathrm{BV}$ stability and convergence to $\operatorname{TV}$-minimizing solutions as $\delta \to 0^+$ with $\alpha(\delta) \to 0$ and $\delta^2 / \alpha(\delta) \to 0$.
2. **Bregman convergence rate:** If a $\operatorname{TV}$-minimizing solution $u^\dagger \in \mathrm{BV}(\Omega)$ satisfies the range source condition $\xi^\dagger = A^* w \in \partial \operatorname{TV}(u^\dagger)$ for some $w \in Y$, then choosing $\alpha(\delta) = c \delta$ ($c > 0$) yields $D_{\operatorname{TV}}^{\xi^\dagger}(u_{\alpha(\delta)}^\delta, u^\dagger) = O(\delta)$.

## Expansion

Break this umbrella result into four modular lemmas before proof development: (1) Poincaré–Wirtinger coercivity in $\mathrm{BV}(\Omega)$ showing that $A \mathbf{1}_\Omega \ne 0$ controls the mean value $\int_\Omega u\, dx$ from $\|A u\|_Y$ and $\operatorname{TV}(u; \Omega)$, yielding $\mathrm{BV}$-boundedness of sublevel sets; (2) continuous Sobolev–$\mathrm{BV}$ embedding $\mathrm{BV}(\Omega) \hookrightarrow L^q(\Omega)$ for $1 \le q \le d/(d-1)$ (and $q = 2$ for $d \le 2$); (3) weak-$*$ $\mathrm{BV}$ stability and convergence by applying Banach-space variational well-posedness; and (4) explicit subdifferential characterization of calibrable sets (such as balls, where $\mathbf{1}_{B_r}$ satisfies the TV source condition) paired with the Burger–Osher $O(\delta)$ Bregman rate.

## Depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)
- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Burger–Osher linear Bregman-distance convergence rate under a range source condition](burger-osher-range-source-condition-rate.md)

## Proof depends on

- [Existence, stability, and convergence of Banach-space variational regularization](variational-tikhonov-existence-stability-convergence.md)
- [Lower semicontinuity and compact embedding of $\mathrm{BV}(\Omega)$](bv-lower-semicontinuity-and-compactness.md)
- [Burger–Osher linear Bregman-distance convergence rate under a range source condition](burger-osher-range-source-condition-rate.md)
- [Fleming–Rishel coarea formula for $\mathrm{BV}(\Omega)$ functions](coarea-formula-for-bv-functions.md)

## Sources

- R. Acar and C. R. Vogel, [*Analysis of bounded variation penalty methods for ill-posed problems*](https://doi.org/10.1088/0266-5611/10/6/003), Inverse Problems 10(6) (1994), 1217–1229: Section 3.
- M. Burger and S. Osher, [*Convergence rates of convex variational regularization*](https://doi.org/10.1088/0266-5611/20/5/005), Inverse Problems 20(5) (2004), 1411–1421: Section 4.
