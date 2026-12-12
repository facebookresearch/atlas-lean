# Pointwise sector IQC for smooth strongly convex gradients

For every $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ with $0 \le \mu < L < \infty$ and every pair $(y, y_\star)$, the gradient map $\Delta = \nabla f$ satisfies the pointwise sector IQC with symmetric multiplier $M_{\text{sec}} = \begin{pmatrix} -2\mu L & L + \mu \\ L + \mu & -2 \end{pmatrix}$.

Let $0 \le \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$, and let $y, y_\star \in \mathbb{R}^d$ with $u = \nabla f(y)$ and $u_\star = \nabla f(y_\star)$. Define $\tilde{y} := y - y_\star$ and $\tilde{u} := u - u_\star$. Then $\nabla f$ satisfies the **sector quadratic constraint**

$$
\begin{pmatrix} \tilde{y} \\ \tilde{u} \end{pmatrix}^\top \!\left(\begin{pmatrix} -2\mu L & L + \mu \\ L + \mu & -2 \end{pmatrix} \otimes I_d\right) \begin{pmatrix} \tilde{y} \\ \tilde{u} \end{pmatrix} \ge 0.
$$

Proof: expanding the left-hand side gives

$$
-2\mu L \|\tilde{y}\|^2 + 2(L + \mu)\langle \tilde{y}, \tilde{u} \rangle - 2\|\tilde{u}\|^2 = 2\langle \tilde{u} - \mu \tilde{y},\, L \tilde{y} - \tilde{u} \rangle.
$$

Because $\phi(x) := f(x) - \frac{\mu}{2}\|x\|^2$ lies in $\mathcal{F}_{0, L - \mu}(\mathbb{R}^d)$, the Baillon–Haddad theorem gives $\frac{1}{L - \mu}\|\nabla \phi(y) - \nabla \phi(y_\star)\|^2 \le \langle \nabla \phi(y) - \nabla \phi(y_\star),\, y - y_\star \rangle$. Multiplying through by $2(L - \mu) > 0$ and substituting $\nabla \phi(y) - \nabla \phi(y_\star) = \tilde{u} - \mu \tilde{y}$ yields $2\langle \tilde{u} - \mu \tilde{y},\, L \tilde{y} - \tilde{u} \rangle \ge 0$ identically. When $y_\star = x_\star$ is a minimizer ($u_\star = 0$), this holds at every iteration $k \ge 0$ as a pointwise IQC (hence a $\rho$-hard IQC for all $\rho \in (0, 1]$).

## Depends on

- [Pointwise and dynamic discrete-time integral quadratic constraints](pointwise-and-dynamic-integral-quadratic-constraints.md)
- [Baillon–Haddad theorem](../function-and-operator-interpolation/baillon-haddad-equivalence.md)
- [Exact interpolation conditions for cocoercive and strongly monotone operators](../function-and-operator-interpolation/cocoercive-and-strongly-monotone-operator-interpolation.md)

## Proof depends on

- [Baillon–Haddad theorem](../function-and-operator-interpolation/baillon-haddad-equivalence.md)
- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Lemma 6, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
