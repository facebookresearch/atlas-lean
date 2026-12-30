# The smoothed max-type function has a Lipschitz gradient

Let $E$ be a real Hilbert space (a complete real inner product space), $F$ a real inner product space, $A : E \to F$ continuous and linear, $Q \subseteq F$ compact, $\varphi$ lower semicontinuous and convex on $Q$, $d$ lower semicontinuous and $\sigma$-strongly convex on $Q$ with $\sigma > 0$ (so $Q$ is convex), and $\mu > 0$. Then the [smoothed max-type function](smoothed-max.md) $f_\mu$ is convex and differentiable, and

$$
\|\nabla f_\mu(x) - \nabla f_\mu(y)\| \le \frac{\|A\|^2}{\mu \sigma} \|x - y\| \qquad (x, y \in E).
$$

Completeness of $E$ is what makes the gradient exist; neither space need be finite-dimensional, $F$ need not be complete, and semicontinuity of $\varphi$ and $d$ is used only so that the maximum over the compact set $Q$ is attained. For empty $Q$, $f_\mu$ is the constant $0$.

The source proves this on finite-dimensional spaces for arbitrary norms on $E$ and $F$, with $\|A\|_{1,2}$ the operator norm between them and the dual norm on gradients, for nonempty compact convex $Q$ and continuous $\varphi$ and $d$. Its Euclidean case is the special case of the statement here; for non-Euclidean norms the source is more general. The source also identifies the gradient, $\nabla f_\mu(x) = A^* u_\mu(x)$ with $u_\mu(x)$ the unique maximiser, which is not part of this statement.

## Background

- [Uniform approximation by the smoothed function](smoothed-max-approximation.md): the approximation error $\mu D$ that balances this Lipschitz constant.
- [Optimal rate of Nesterov's scheme started at $\gamma_0 = L$](../accelerated-gradient-methods/estimate-sequence-optimal-rate.md): the optimal method applied to $f_\mu$ in the source's Theorem 3.

## Sources

- Yu. Nesterov, *Smooth minimization of non-smooth functions*, Math. Program. 103 (2005) 127–152, Theorem 1.
