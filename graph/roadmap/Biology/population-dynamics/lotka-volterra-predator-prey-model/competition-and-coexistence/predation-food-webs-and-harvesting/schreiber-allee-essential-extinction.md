# Schreiber's essential extinction theorem for Allee effects with chaotic transients

A unimodal population map with an Allee effect exhibits essential extinction—almost every initial condition goes extinct while a Cantor set persists—when its maximal value is mapped into the extinction basin.

Let $F(x) = xf(x)$ be a $C^2$ map of $[0, \infty)$ with $F(0) = 0$, $0 < F'(0) < 1$ (extinction is locally stable), a unique critical point $c > 0$ (maximum), negative Schwarzian derivative on $(0, \infty)$, and positive fixed points $0 < a < b$, where $a$ is the Allee threshold, so $F^n(x) \to 0$ for $0 \le x < a$.

**Theorem (Schreiber, 2003).** If $F^2(c) < a$, that is, the image of the maximal population size $F(c)$ is mapped into the extinction basin, then the system exhibits essential extinction: the set of initial conditions that do not go extinct is an invariant Cantor set of Lebesgue measure zero, and

$$
\lim_{n \to \infty} F^n(x) = 0 \quad \text{for Lebesgue-almost every } x \ge 0.
$$

If instead $F^2(c) > a$ and $F$ maps $[a, F(c)]$ into itself, a positive-measure set persists. Long chaotic transients precede extinction near the threshold $F^2(c) = a$.

## Depends on

None.

## Proof depends on

- [Banach's fixed-point theorem](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Unimodal population maps with Allee effects and the extinction basin.
2. Construction of the invariant Cantor set of persistent orbits and its zero Lebesgue measure using negative Schwarzian derivative.
3. Essential extinction, the persistence alternative and estimates of transient times.

## Sources

- [S. J. Schreiber, *Allee effects, extinctions, and chaotic transients in simple population models*, Theor. Popul. Biol. 64 (2003), 201-209](https://doi.org/10.1016/S0040-5809%2803%2900072-8)
