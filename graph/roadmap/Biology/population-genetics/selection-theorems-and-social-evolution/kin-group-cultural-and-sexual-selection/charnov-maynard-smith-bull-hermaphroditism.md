# Charnov–Maynard Smith–Bull theorem on hermaphroditism versus separate sexes

For an organism allocating resources between male and female function, Charnov, Maynard Smith and Bull showed that an interior allocation satisfying the marginal-value condition resists nearby allocations when the gain curves are saturating and is invaded by nearby allocations when they are accelerating; with convex gains, pure male and pure female strategies invade.

Let an individual allocate a fraction $r \in [0,1]$ to male function, with gains $m(r)$ and $f(1-r)$, where $m, f$ are increasing, twice continuously differentiable and vanish at $0$; let the fitness of a rare allocation $r$ against resident $r_0$ be $W(r, r_0) = m(r)/m(r_0) + f(1-r)/f(1-r_0)$, and let $r_0 \in (0,1)$ satisfy $m'(r_0)/m(r_0) = f'(1-r_0)/f(1-r_0)$.

**Theorem (Charnov, Maynard Smith and Bull, 1976).** Under the hypotheses above, $r_0$ is a strict local maximum of $W(\cdot, r_0)$, so no nearby allocation can invade, if

$$
\frac{m''(r_0)}{m(r_0)} + \frac{f''(1 - r_0)}{f(1 - r_0)} < 0,
$$

If this sum is positive, allocations near $r_0$ invade, but this local condition alone does not make the pure strategies $r \in \{0, 1\}$ invade. If $m$ and $f$ are strictly convex on $[0,1]$, then $W(\cdot, r_0)$ is strictly convex with its minimum at $r_0$, so $W(0, r_0) > 2$ and $W(1, r_0) > 2$ and both pure strategies invade, favouring separate sexes. If $m$ and $f$ are concave on $[0,1]$, $r_0$ maximizes $W(\cdot, r_0)$ globally, possibly not strictly (for $m(r) = f(r) = r$ the fitness is constant).

## Depends on

- [Shaw–Mohler invasion fitness](../fisher-s-sex-ratio-principle/w.md)

## Proof depends on

- [Shaw–Mohler invasion fitness](../fisher-s-sex-ratio-principle/w.md)
- [Convergence stability](../../../population-dynamics/classification-of-adaptive-dynamics-singular-str/convergence-stable-iff-and-gradient.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sex-allocation fitness set and the Shaw–Mohler fitness.
2. First- and strict second-order conditions at an interior allocation.
3. Concave gains and global but possibly non-strict maximality; linear example.

## Sources

- [E. L. Charnov, J. Maynard Smith and J. J. Bull, *Why be an hermaphrodite?*, Nature 263 (1976), 125–126](https://doi.org/10.1038/263125a0)
