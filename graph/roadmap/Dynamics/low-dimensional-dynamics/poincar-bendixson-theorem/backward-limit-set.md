# Backward limit set of an integral curve

Let $n$ be a natural number, let $U\subseteq\mathbb R^n$ be open and let $f:\mathbb R^n\to\mathbb R^n$, regarded on $U$ as a vector field $x\mapsto f(x)$. For $x\in U$ let $I_x\subseteq\mathbb R$ be the [domain of the maximal integral curve](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mintegral-curve-domain.md) starting at $x$ and let $u_x(t)\in U$ be the value of the [maximal flow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md) at $(t,x)$. The *backward limit set* $\omega_-(x)$ is the set of the points $y\in U$ for which some sequence $t_j\in I_x$ satisfies

$$
t_j\to-\infty\qquad\text{and}\qquad u_x(t_j)\to y.
$$

Limit points are taken in $U$ only, and $\omega_-(x)$ is empty when $I_x$ is bounded below. Only the values of $f$ on $U$ matter. The definition does not require $f$ to be $C^1$; when it is, $u_x$ is the maximal solution of $u'=f(u)$ with $u(0)=x$. The [forward limit set](forward-limit-set.md) has $t_j\to+\infty$ instead.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, author’s preliminary version, §6.2, (6.7)–(6.9), pp. 188–189; §6.3, definition preceding Lemma 6.5, p. 193.
