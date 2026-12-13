# Topkis's monotonicity theorem

Let $X$ be a lattice, $T$ a partially ordered set, and $t \mapsto S_t$ an ascending map from $T$ to subsets of $X$ (see [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md)). Let $f : X \times T \to \mathbb{R}$ be such that $f(\cdot, t)$ is supermodular on $X$ for every $t \in T$ and $f$ has increasing differences in $(x, t)$. Then the map

$$t \mapsto \operatorname*{arg\,max}_{x \in S_t} f(x, t)$$

is ascending on $T$.

## Remarks

Topkis states the result for minimization; applied to $-f$, it says that minimizers of $f$ move up in the strong set order when each $f(\cdot, t)$ is submodular and $-f$ has increasing differences. Milgrom and Shannon (Theorem 5) state the same sufficient condition with the constraint set also varying, and the [Milgrom–Shannon theorem](milgrom-shannon-monotone-comparative-statics.md) weakens it to an ordinal condition that is also necessary.

## Depends on

- [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md)

## Proof sketch

Let $t \le t'$ in $T$, let $x$ maximize $f(\cdot, t)$ over $S_t$, and let $x'$ maximize $f(\cdot, t')$ over $S_{t'}$. Since the constraint map is ascending, $x \wedge x' \in S_t$ and $x \vee x' \in S_{t'}$. Optimality of $x$, supermodularity of $f(\cdot, t)$, increasing differences (applied to $x' \le x \vee x'$ and $t \le t'$) and optimality of $x'$ give

$$0 \ge f(x \vee x', t') - f(x', t') \ge f(x \vee x', t) - f(x', t) \ge f(x, t) - f(x \wedge x', t) \ge 0.$$

So every difference vanishes: $x \vee x'$ maximizes $f(\cdot, t')$ over $S_{t'}$ and $x \wedge x'$ maximizes $f(\cdot, t)$ over $S_t$. This is the strong set order relation between the two sets of maximizers; if either set is empty the relation holds trivially.

## Sources

- Donald M. Topkis, "Minimizing a Submodular Function on a Lattice", *Operations Research* 26(2):305–321, 1978, [doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305), Theorem 6.1.
- Paul Milgrom and Chris Shannon, "Monotone Comparative Statics", *Econometrica* 62(1):157–180, 1994, [doi:10.2307/2951479](https://doi.org/10.2307/2951479), Theorem 5 (p. 164).
