# Hale-Waltman persistence theorem for infinite-dimensional semiflows

An asymptotically smooth, point-dissipative semiflow on a complete metric space is uniformly persistent, and has an interior global attractor, when its boundary attractor admits an acyclic isolated covering whose stable sets avoid the interior.

Let $X$ be a closed subset of a complete metric space, $X_0 \subset X$ closed and $X^0 = X \setminus X_0$, both forward invariant under a continuous semiflow $T(t)$, $t \ge 0$. Assume $T(t)$ is point dissipative in $X$, asymptotically smooth, and compact for $t > t_0$ (or has a global attractor), and let $A_\partial$ be the maximal compact invariant set of $T|_{X_0}$. Suppose $\tilde A_\partial = \bigcup_{x \in A_\partial} \omega(x)$ has an isolated covering $M_1, \dots, M_k$ by disjoint compact invariant sets isolated in $X$ that is acyclic.

**Theorem (Hale and Waltman, 1989).** If $W^s(M_i) \cap X^0 = \emptyset$ for every $i$, then $X_0$ is a uniform repeller: there is $\eta > 0$ with

$$
\liminf_{t \to \infty} d\bigl(T(t)x, X_0\bigr) \ge \eta \quad \text{for all } x \in X^0,
$$

and the restriction of $T$ to $X^0$ has a global attractor. This applies to delay differential equations and reaction–diffusion systems in population dynamics.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Asymptotically smooth semiflows and global attractors in infinite dimensions.
2. Isolated coverings of the boundary attractor and the acyclicity condition.
3. Proof of uniform repulsion of the boundary and existence of the interior attractor.

## Sources

- [J. K. Hale and P. Waltman, *Persistence in infinite-dimensional systems*, SIAM J. Math. Anal. 20 (1989), 388-395](https://doi.org/10.1137/0520025)
