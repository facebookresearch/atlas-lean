# Thieme's theorem that uniform weak persistence implies uniform strong persistence

For semiflows with a compact attractor of points, uniform weak persistence with respect to a persistence function upgrades automatically to uniform strong persistence.

Let $\Phi$ be a continuous semiflow on a metric space $X$ and $\rho : X \to [0, \infty)$ a continuous persistence function with $\rho(\Phi(t, x)) > 0$ for all $t \ge 0$ whenever $\rho(x) > 0$. Assume $\Phi$ has a compact set $K \subseteq X$ attracting all points of $X_\rho = \{x : \rho(x) > 0\}$ (point dissipativity with asymptotic compactness, or a compact attractor of points).

**Theorem (Thieme, 1993).** If $\Phi$ is uniformly weakly $\rho$-persistent, i.e. there is $\varepsilon > 0$ with $\limsup_{t \to \infty} \rho(\Phi(t, x)) > \varepsilon$ for all $x \in X_\rho$, then it is uniformly strongly $\rho$-persistent: there is $\delta > 0$ with

$$
\liminf_{t \to \infty} \rho\bigl(\Phi(t, x)\bigr) > \delta \quad \text{for all } x \in X_\rho.
$$

The constant $\delta$ may be smaller than $\varepsilon$ but is uniform in $x$.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Persistence functions, uniform weak and uniform strong persistence.
2. Compact attracting sets and the behaviour of orbits near the extinction set.
3. Proof by contradiction with sequences of orbits that dip towards the extinction set, using uniform weak persistence and compactness.

## Sources

- [H. R. Thieme, *Persistence under relaxed point-dissipativity (with application to an endemic model)*, SIAM J. Math. Anal. 24 (1993), 407-435](https://doi.org/10.1137/0524026)
