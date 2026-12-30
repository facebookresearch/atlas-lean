# The $T$-algorithm stops only at a fixed point

Let $T$ be the [update operator](operator.md) in a [finite many-to-many market](../many-to-many-matching/definitions/market.md) with preferences $P$ and decidable equality on each side. Either side may be empty. Let $\nu$ and $\nu'$ be [pre-matchings](pre-matching.md).

If the algorithm starting at $\nu$ [stops at](stopping.md) $\nu'$, meaning that $T^k\nu=\nu'$ for all sufficiently large nonnegative integers $k$, then $\nu'$ belongs to the [fixed-point set](fixed-point-set.md) $\mathcal E(P)$: $T\nu'=\nu'$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1.
