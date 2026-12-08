# Bulinskaya nondegeneracy lemma for smooth random fields

Bulinskaya's lemma ensures that a $C^1$ random vector field $g : U \subset \mathbb{R}^m \to \mathbb{R}^m$ whose pointwise densities at zero are uniformly bounded almost surely has no degenerate zeros where $\det Dg(x) = 0$.

Let $m \ge 1$, let $U \subset \mathbb{R}^m$ be an open set, let $K \subset U$ be compact, and let $g : U \to \mathbb{R}^m$ be a random vector field whose sample paths are almost surely $C^1(U; \mathbb{R}^m)$.

**Lemma (Bulinskaya, 1961; Adler–Taylor, Lemma 11.2.10; Azaïs–Wschebor, Proposition 1.20).** Suppose that for every $x \in U$ the distribution of $g(x)$ admits a Lebesgue density $p_{g(x)} : \mathbb{R}^m \to [0, \infty)$ that is uniformly bounded on $K$ near $0$: there exist $\delta > 0$ and $C < \infty$ such that

$$
\sup_{x \in K} \sup_{\|y\|_2 \le \delta} p_{g(x)}(y) \le C.
$$

Then:

1. Almost surely, $g$ has no *degenerate zero* on $K$:

$$
\mathbb{P}\Bigl(\exists x \in K : g(x) = 0 \text{ and } \det Dg(x) = 0\Bigr) = 0.
$$

2. Almost surely, every zero of $g$ in $K$ is isolated, and the zero set $\{x \in K : g(x) = 0\}$ is finite.

3. Applied on a finite atlas of $S^{N-1}(r)$ to the Riemannian gradient $g = \nabla_{\mathbb{S}} H_N$ of a smooth Gaussian field with non-degenerate gradient covariance, $H_N$ is almost surely a *Morse function* on $S^{N-1}(r)$ with finitely many non-degenerate critical points.

*Proof idea.* On the event that $g$ has a degenerate zero in a small cube $Q$ of side $\varepsilon$, the first-order Taylor bound around that zero forces $g(x_Q)$ at the center $x_Q$ of $Q$ to lie within distance $o(\varepsilon)$ of a hyperplane of codimension $1$ (the range of $Dg(x_0)$), which has volume $o(\varepsilon^m)$ in $\mathbb{R}^m$. Covering $K$ by $O(\varepsilon^{-m})$ cubes and applying the uniform density bound $C$ yields probability $O(\varepsilon^{-m} \cdot o(\varepsilon^m)) \to 0$ as $\varepsilon \downarrow 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics, Springer, 2007, Lemma 11.2.10, [doi:10.1007/978-0-387-48116-6](https://doi.org/10.1007/978-0-387-48116-6).
- J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley, 2009, Chapter 1, Proposition 1.20 and Chapter 6, Proposition 6.5, [doi:10.1002/9780470434642](https://doi.org/10.1002/9780470434642).
