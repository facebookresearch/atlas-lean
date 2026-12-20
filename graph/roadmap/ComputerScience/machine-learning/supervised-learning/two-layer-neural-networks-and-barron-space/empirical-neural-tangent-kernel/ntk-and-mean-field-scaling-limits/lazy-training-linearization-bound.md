# Lazy training and linearization bound under large output scaling

Rescaling a smooth model $h$ by $\alpha \gg 1$ around an initialization with $h(w_0) = 0$ keeps gradient flow within $O(1/\alpha^2)$ in parameters and $O(1/\alpha)$ in predictions of its linearized trajectory, suppressing feature learning.

Let $p \ge 1$, let $F$ be a real Hilbert space, let $h : \mathbb{R}^p \to F$ be differentiable with locally Lipschitz derivative $Dh$ around $w_0 \in \mathbb{R}^p$ satisfying $h(w_0) = 0$, and let $R : F \to [0, \infty)$ be a smooth loss with Lipschitz gradient.

For any scaling parameter $\alpha > 0$, define the rescaled model $h_\alpha(w) = \alpha h(w)$ and the scaled-time gradient flow

$$
\dot{w}_\alpha(t) = -\frac{1}{\alpha^2} \nabla (R \circ h_\alpha)\bigl(w_\alpha(t)\bigr), \qquad w_\alpha(0) = w_0,
$$

and let $\bar{w}_\alpha(t)$ solve the corresponding linearized flow for $\bar{h}_\alpha(w) = \alpha Dh(w_0)(w - w_0)$ from $\bar{w}_\alpha(0) = w_0$.

1. **Finite-horizon lazy regime (Theorem 2.2).** For every fixed finite time horizon $T > 0$, as $\alpha \to +\infty$, parameter displacement satisfies $\sup_{t \le T} \|w_\alpha(t) - w_0\|_2 = O(\alpha^{-1})$, the linearized gap satisfies $\sup_{t \le T} \|w_\alpha(t) - \bar{w}_\alpha(t)\|_2 = O(\alpha^{-2})$, and the prediction discrepancy satisfies

    $$
    \sup_{t \in [0, T]} \bigl\|h_\alpha(w_\alpha(t)) - \bar{h}_\alpha(\bar{w}_\alpha(t))\bigr\|_F = O\!\left(\frac{1}{\alpha}\right).
    $$

2. **Uniform-in-time extension (Theorem 2.4).** Suppose $R$ is $M$-smooth and $m$-strongly convex with minimizer $y^*$ and condition number $\kappa = M/m$, that $Dh$ is Lipschitz with constant $\operatorname{Lip}(Dh)$, and that $Dh(w_0)$ is onto $F$: the smallest singular value $\sigma_{\min}$ of its adjoint $Dh(w_0)^\top$ is positive. Without the condition $h(w_0) = 0$, if $\|h(w_0)\| \le C_0 := \sigma_{\min}^3 / (32 \kappa^{3/2} \|Dh(w_0)\| \operatorname{Lip}(Dh))$ and $\alpha > \|y^*\| / C_0$, then for all $t \ge 0$

    $$
    \|\alpha h(w_\alpha(t)) - y^*\| \le \sqrt{\kappa}\, \|\alpha h(w_0) - y^*\| \exp(-m \sigma_{\min}^2 t / 4).
    $$

    If moreover $h(w_0) = 0$, then as $\alpha \to \infty$, $\sup_{t \ge 0} \|w_\alpha(t) - w_0\| = O(1/\alpha)$, $\sup_{t \ge 0} \|h_\alpha(w_\alpha(t)) - \bar{h}_\alpha(\bar{w}_\alpha(t))\| = O(1/\alpha)$ and $\sup_{t \ge 0} \|w_\alpha(t) - \bar{w}_\alpha(t)\| = O(\log \alpha / \alpha^2)$, unlike the finite-horizon $O(1/\alpha^2)$.

## Depends on

- [Empirical neural tangent kernel](../ntk.md)
- [Gradient-flow identity for the neural tangent kernel](../gradient-flow-identity.md)
- [Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Proof depends on

- [Empirical neural tangent kernel](../ntk.md)
- [Gradient-flow identity for the neural tangent kernel](../gradient-flow-identity.md)
- [Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- L. Chizat, E. Oyallon, and F. Bach, *On lazy training in differentiable programming*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), Theorems 2.2 and 2.4. <https://proceedings.neurips.cc/paper/2019/hash/ae614c557843b1df326cb29c57225459-Abstract.html>
