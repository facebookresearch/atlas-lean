# Proximal gradient (forward-backward) method

The proximal gradient (forward-backward) method solves the composite minimization problem $\min_{x \in H} F(x) = f(x) + g(x)$ with $f \in \mathcal{F}_{\mu, L}(H)$ and $g \in \mathcal{F}_{0, \infty}(H)$ by iterating $x_{k+1} = \operatorname{prox}_{h g}(x_k - h \nabla f(x_k))$ with step size $h > 0$.

Let $H$ be a real Hilbert space, let $0 \le \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(H)$, let $g \in \mathcal{F}_{0, \infty}(H)$ be proper, lower semicontinuous, and convex, and let $F(x) := f(x) + g(x)$. For a fixed step size $h > 0$ and initial point $x_0 \in H$, the **proximal gradient (forward-backward) method** generates the sequence $(x_k)_{k \ge 0}$ via

$$
x_{k+1} := \operatorname{prox}_{h g}\bigl(x_k - h \nabla f(x_k)\bigr) = \operatorname*{argmin}_{y \in H}\left\{ g(y) + \frac{1}{2h}\|y - (x_k - h\nabla f(x_k))\|^2 \right\}.
$$

Equivalently, the implicit step defines a subgradient $s_{k+1} \in \partial g(x_{k+1})$ satisfying

$$
x_{k+1} = x_k - h\bigl(\nabla f(x_k) + s_{k+1}\bigr), \qquad s_{k+1} = \frac{x_k - x_{k+1}}{h} - \nabla f(x_k) \in \partial g(x_{k+1}).
$$

A point $x_\star \in H$ minimizes $F$ if and only if $0 \in \nabla f(x_\star) + \partial g(x_\star)$, equivalently $x_\star = \operatorname{prox}_{h g}(x_\star - h \nabla f(x_\star))$. Because $x_{k+1}$ is a linear combination of $x_k$, $\nabla f(x_k)$, and $s_{k+1}$, composite PEP formulations encode proximal gradient exactly using $\mathcal{F}_{\mu, L}$ interpolation on $f$ and $\mathcal{F}_{0, \infty}$ interpolation on $g$.

## Depends on

- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)
- [The proximal map of a lower semicontinuous convex function](../../../projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)
- [Resolvent and Cayley operator of a maximally monotone operator](../function-and-operator-interpolation/resolvent-and-cayley-operator.md)

## Proof depends on

- [The proximal map of a lower semicontinuous convex function](../../../projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)
- [Fermat's rule for convex functions](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/fermat-s-rule-for-convex-functions.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case convergence rates of the proximal gradient method for composite convex minimization," *Journal of Optimization Theory and Applications* 178(2):455–476, 2018, Section 2, [doi:10.1007/s10957-018-1298-1](https://doi.org/10.1007/s10957-018-1298-1).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Section 28.5, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
