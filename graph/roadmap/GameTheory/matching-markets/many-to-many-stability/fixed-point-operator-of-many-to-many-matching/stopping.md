# Stopping the $T$-algorithm

In a [finite many-to-many market](../many-to-many-matching/definitions/market.md) with decidable equality on each side, either side may be empty. Starting at a [pre-matching](pre-matching.md) $\nu$, the $T$-algorithm repeatedly applies the [update operator](operator.md) $T$. Write $T^k\nu$ for the result after $k$ updates, with $T^0\nu=\nu$.

The algorithm *stops at* a pre-matching $\nu'$ if and only if there is a nonnegative integer $K$ such that $T^k\nu=\nu'$ for every integer $k\ge K$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1.
