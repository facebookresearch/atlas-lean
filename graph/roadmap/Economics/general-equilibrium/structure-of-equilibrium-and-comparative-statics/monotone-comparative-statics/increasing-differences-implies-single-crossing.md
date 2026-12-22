# Increasing differences imply the single crossing property

Let $X$ be a lattice, $T$ a partially ordered set, and let $f : X \times T \to \mathbb{R}$ have increasing differences in $(x, t)$, as in [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md). Then $f$ satisfies the single crossing property in $(x; t)$.

## Depends on

- [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md)

## Proof sketch

Let $x \le x'$ in $X$ and $t \le t'$ in $T$. Increasing differences give $f(x', t') - f(x, t') \ge f(x', t) - f(x, t)$, so the left side is nonnegative, respectively positive, whenever the right side is.

## Sources

- Paul Milgrom and Chris Shannon, "Monotone Comparative Statics", *Econometrica* 62(1):157–180, 1994, [doi:10.2307/2951479](https://doi.org/10.2307/2951479), Section 3 (p. 164).
