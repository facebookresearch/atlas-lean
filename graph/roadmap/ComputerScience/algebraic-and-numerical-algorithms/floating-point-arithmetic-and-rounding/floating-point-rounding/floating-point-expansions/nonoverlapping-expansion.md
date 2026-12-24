# Nonoverlapping floating-point expansion

Let $K$ be a linearly ordered field with a floor function, $p$ a natural number and $x \in K$. An *expansion* of $x$ at precision $p$ is a finite list $(x_1, \ldots, x_n)$ of [binary floating-point numbers](../is-float.md) with at most $p$ bits in their significands and unbounded exponents, whose exact sum is $x = x_n + \dots + x_1$. An expansion is *nonoverlapping* if the components at every two distinct positions are [nonoverlapping](../nonoverlapping.md): for a pair $a,b$, there are integers $r,s$ with $a = r 2^s$ and $|b| < 2^s$, or with $b = r 2^s$ and $|a| < 2^s$. For nonzero components, the least significant nonzero bit of one magnitude is more significant than the most significant nonzero bit of the other. Zero overlaps no number. The list need not be sorted, and the empty list represents exactly zero.

For example, in four-bit arithmetic $1100$ and $-10.1$ are nonoverlapping, while $101$ and $10$ overlap.

## Related topics

- [Nonadjacent floating-point expansion](nonadjacent-expansion.md)

## Sources

- J. R. Shewchuk, "Adaptive precision floating-point arithmetic and fast robust geometric predicates", *Discrete & Computational Geometry* 18(3):305–363, 1997; technical report version CMU-CS-96-140R, Section 2.1, the definitions of expansion, nonoverlapping (with the formal version in footnote 2) and adjacent. <https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf>
