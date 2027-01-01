# Supermodular functions are quasisupermodular

Let $X$ be a lattice and let $f : X \to \mathbb{R}$ be supermodular, as in [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md). Then $f$ is quasisupermodular.

## Depends on

- [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md)

## Proof sketch

Let $x, y \in X$. Supermodularity gives $f(x \vee y) - f(y) \ge f(x) - f(x \wedge y)$. Hence $f(x) \ge f(x \wedge y)$ implies $f(x \vee y) \ge f(y)$, and $f(x) > f(x \wedge y)$ implies $f(x \vee y) > f(y)$.

## Sources

- Paul Milgrom and Chris Shannon, "Monotone Comparative Statics", *Econometrica* 62(1):157–180, 1994, [doi:10.2307/2951479](https://doi.org/10.2307/2951479), Section 3 (p. 164).
