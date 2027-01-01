# Total-variation regularization for linear inverse problems

For a bounded linear forward operator $A : L^q(\Omega) \to Y$ ($1 \le q \le d/(d-1)$, covering $q = 2$ for $d \le 2$) not annihilating constants ($A \mathbf{1}_\Omega \ne 0$), total-variation regularization $\min \frac{1}{2}\|A u - y^\delta\|_Y^2 + \alpha \operatorname{TV}(u; \Omega)$ is well-posed on $\mathrm{BV}(\Omega)$ and attains an $O(\delta)$ Bregman-distance rate under a range source condition.

**Theorem (Acar–Vogel, 1994; Burger–Osher, 2004).** Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, let $1 \le q \le d/(d-1)$ (any $1 \le q < \infty$ when $d = 1$; in particular $q = 2$ is admissible whenever $d \in \{1, 2\}$), let $Y$ be a real Hilbert space, and let $A : L^q(\Omega) \to Y$ be a bounded linear operator satisfying $A \mathbf{1}_\Omega \ne 0$.

1. **Coercivity and well-posedness:** For every $\alpha > 0$ and $y^\delta \in Y$, the functional $J_\alpha(u; y^\delta) = \frac{1}{2}\|A u - y^\delta\|_Y^2 + \alpha \operatorname{TV}(u; \Omega)$ is well-defined on $\mathrm{BV}(\Omega)$ (via the continuous embedding $\mathrm{BV}(\Omega) \hookrightarrow L^q(\Omega)$), has weakly-$*$ $\mathrm{BV}$-compact sublevel sets, admits a global minimizer $u_\alpha^\delta \in \mathrm{BV}(\Omega)$ (unique if $A$ is injective), and satisfies weak-$*$ $\mathrm{BV}$ stability and convergence to $\operatorname{TV}$-minimizing solutions as $\delta \to 0^+$ with $\alpha(\delta) \to 0$ and $\delta^2 / \alpha(\delta) \to 0$.
2. **Bregman convergence rate:** If a $\operatorname{TV}$-minimizing solution $u^\dagger \in \mathrm{BV}(\Omega)$ satisfies the range source condition $\xi^\dagger = A^* w \in \partial \operatorname{TV}(u^\dagger)$ for some $w \in Y$, then choosing $\alpha(\delta) = c \delta$ ($c > 0$) yields $D_{\operatorname{TV}}^{\xi^\dagger}(u_{\alpha(\delta)}^\delta, u^\dagger) = O(\delta)$.

## Expansion

- The continuous embedding $\mathrm{BV}(\Omega) \hookrightarrow L^q(\Omega)$ for $1 \le q \le d/(d-1)$ when $d \ge 2$ and for every finite $q \ge 1$ when $d = 1$.
- The Poincaré–Wirtinger inequality for $\mathrm{BV}(\Omega)$ and a bound on the absolute value of the mean of $u$ in terms of $\|Au\|_Y$ and $\operatorname{TV}(u;\Omega)$ when $A\mathbf{1}_\Omega \ne 0$.
- Boundedness in $\mathrm{BV}(\Omega)$ of the sublevel sets of $J_\alpha(\cdot;y^\delta)$.
- Weak convergence in $L^{d/(d-1)}(\Omega)$ of weak-$*$ convergent $\mathrm{BV}(\Omega)$ sequences when $d \ge 2$.
- Weak-$*$ stability of minimizers for fixed $\alpha$ and subsequential convergence to $\operatorname{TV}$-minimizing solutions under the stated parameter conditions and the noise bound $\|y^\delta-Au^\dagger\|_Y \le \delta$.

## Depends on

- [Bounded Lipschitz domain](../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)
- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)
- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Subdifferential of a convex function](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)
- [Burger–Osher linear Bregman-distance convergence rate under a range source condition](burger-osher-range-source-condition-rate.md)

## Proof depends on

- [Existence, stability, and convergence of Banach-space variational regularization](variational-tikhonov-existence-stability-convergence.md)
- [Lower semicontinuity and compact embedding of $\mathrm{BV}(\Omega)$](bv-lower-semicontinuity-and-compactness.md)
- [Banach–Alaoglu–Bourbaki theorem](../../banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Bounded operators preserve weak convergence (weak topology form)](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-weak-space-apply-of-tendsto-weak.md)
- [Weak lower semicontinuity of the norm (weak topology form)](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-tendsto-weak-spac.md)
- [Burger–Osher linear Bregman-distance convergence rate under a range source condition](burger-osher-range-source-condition-rate.md)
- [Fleming–Rishel coarea formula for $\mathrm{BV}(\Omega)$ functions](coarea-formula-for-bv-functions.md)

## Sources

- R. Acar and C. R. Vogel, [*Analysis of bounded variation penalty methods for ill-posed problems*](https://doi.org/10.1088/0266-5611/10/6/003), Inverse Problems 10(6) (1994), 1217–1229: Section 3.
- M. Burger and S. Osher, [*Convergence rates of convex variational regularization*](https://doi.org/10.1088/0266-5611/20/5/005), Inverse Problems 20(5) (2004), 1411–1421: Section 4.
