# Baillon–Haddad theorem

For a Fréchet differentiable convex function $f \colon H \to \mathbb{R}$ on a real Hilbert space $H$ and $L > 0$, the gradient $\nabla f$ is $L$-Lipschitz continuous if and only if $\nabla f$ is $\frac{1}{L}$-cocoercive, and equivalently if and only if $f$ satisfies the quadratic co-coercive inequality for all pairs of points.

Let $H$ be a real Hilbert space, let $f \colon H \to \mathbb{R}$ be convex and Fréchet differentiable everywhere on $H$, and let $L > 0$. The following four conditions are equivalent for all $x, y \in H$:

1. $\nabla f$ is $L$-Lipschitz continuous: $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$.
2. $f$ satisfies the quadratic upper bound (descent inequality): $f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2}\|y - x\|^2$.
3. $f$ satisfies the two-point smooth convex inequality $f(y) \ge f(x) + \langle \nabla f(x), y - x \rangle + \frac{1}{2L}\|\nabla f(y) - \nabla f(x)\|^2$.
4. $\nabla f$ is $\frac{1}{L}$-cocoercive: $\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge \frac{1}{L}\|\nabla f(x) - \nabla f(y)\|^2$.

In particular, the equivalence between $L$-Lipschitz continuity and $\frac{1}{L}$-cocoercivity reads

$$
\bigl(\forall x, y \in H,\; \|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|\bigr) \iff \bigl(\forall x, y \in H,\; \langle \nabla f(x) - \nabla f(y), x - y \rangle \ge \frac{1}{L}\|\nabla f(x) - \nabla f(y)\|^2\bigr).
$$

## Sources

- J.-B. Baillon and G. Haddad, "Quelques propriétés des opérateurs angle-bornés et $n$-cycliquement monotones," *Israel Journal of Mathematics* 26(2):137–150, 1977, Corollaire 10, [doi:10.1007/BF03007664](https://doi.org/10.1007/BF03007664).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Theorem 18.15, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
