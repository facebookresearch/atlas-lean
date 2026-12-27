# Nonadjacent floating-point expansion

Work in a linearly ordered field with a floor function. Two binary floating-point components $a,b$ are *adjacent* if at least one of $(a,b)$, $(2a,b)$ and $(a,2b)$ fails the [nonoverlap test](../nonoverlapping.md), where doubling is exact.

For a natural number $p$ and a value $x$ in the field, a finite list is a *nonadjacent expansion* of $x$ at precision $p$ if it is a [nonoverlapping expansion](nonoverlapping-expansion.md) of $x$ at that precision and no pair of components at distinct positions is adjacent. The list need not be sorted, and the empty list represents exactly zero.

## Sources

- J. R. Shewchuk, "Adaptive precision floating-point arithmetic and fast robust geometric predicates", *Discrete & Computational Geometry* 18(3):305–363, 1997; technical report version CMU-CS-96-140R, Section 2.1, the definition of adjacent (not read; unverified).
