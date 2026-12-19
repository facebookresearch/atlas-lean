# Generalized subdifferential Bregman distance

For a proper convex functional $\mathcal{R} : X \to (-\infty, \infty]$ on a real Banach space and a subgradient $\xi \in \partial \mathcal{R}(v)$, the generalized Bregman distance measures the nonnegative gap between $\mathcal{R}(u)$ and its supporting affine minorant at $v$.

Let $X$ be a real Banach space with continuous dual $X^*$, and let $\mathcal{R} : X \to (-\infty, \infty]$ be a proper convex functional. For $v \in \mathcal{D}(\mathcal{R})$ with nonempty [convex subdifferential](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md) $\partial \mathcal{R}(v) \subseteq X^*$ and a chosen subgradient $\xi \in \partial \mathcal{R}(v)$, the **generalized Bregman distance** from $v$ to $u \in X$ with respect to $\xi$ is

$$
D_{\mathcal{R}}^{\xi}(u, v) := \mathcal{R}(u) - \mathcal{R}(v) - \langle \xi, u - v \rangle_{X^*, X} \in [0, \infty],
$$

where the value is $+\infty$ whenever $u \notin \mathcal{D}(\mathcal{R})$. When both $\xi_u \in \partial \mathcal{R}(u)$ and $\xi_v \in \partial \mathcal{R}(v)$ exist, the **symmetric Bregman distance** is

$$
D_{\mathcal{R}}^{\mathrm{sym}}(u, v; \xi_u, \xi_v) := D_{\mathcal{R}}^{\xi_v}(u, v) + D_{\mathcal{R}}^{\xi_u}(v, u) = \langle \xi_u - \xi_v, u - v \rangle_{X^*, X} \ge 0.
$$

When $\mathcal{R}$ is Gâteaux differentiable at $v$, $\partial \mathcal{R}(v) = \{\mathcal{R}'(v)\}$. If $\mathcal{R}$ is also finite on all of $X$, then $D_{\mathcal{R}}^{\mathcal{R}'(v)}(u,v)$ agrees, for every $u\in X$, with the formula for the [smooth Bregman divergence](../../convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md) at base point $v$. Extending to arbitrary subgradients handles nonsmooth regularizers such as $\ell^1$ and total variation.

## Depends on

- [Subdifferential of a convex function](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Proof depends on

- [Subdifferential of a convex function](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Sources

- L. M. Bregman, [*The relaxation method of finding the common point of convex sets and its application to the solution of problems in convex programming*](https://doi.org/10.1016/0041-5553(67)90040-7), USSR Comput. Math. Math. Phys. 7(3) (1967), 200–217.
- M. Burger and S. Osher, [*Convergence rates of convex variational regularization*](https://doi.org/10.1088/0266-5611/20/5/005), Inverse Problems 20(5) (2004), 1411–1421: Section 2.
