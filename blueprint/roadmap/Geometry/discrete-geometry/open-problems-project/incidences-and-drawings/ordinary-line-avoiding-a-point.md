# An ordinary line avoiding a prescribed point

Let $P\subseteq\mathbb{R}^2$ be a magic configuration with $n\ge 2$ points. Suppose no affine line contains at least $n-1$ points of $P$. For every $p\in P$, an ordinary line of $P$ avoids $p$.

## Depends on

- [Magic configurations of weighted planar points](magic-configurations-of-weighted-planar-points.md)
- [Ordinary lines of a finite planar point set](../../part-04/growth-of-the-number-of-ordinary-lines/ordinary-lines.md)

## Proof depends on

- [Kelly–Moser lower bound for ordinary lines](kelly-moser-ordinary-lines-bound.md), applied to $P\setminus\{p\}$ and $P$.

## Expansion

Link the counting step of the proof: under the assumption that every ordinary line of $P$ contains $p$, each ordinary line of $P\setminus\{p\}$ must also contain $p$. The argument counts the points of $P\setminus\{p\}$ used by those lines and the points still available for ordinary lines through $p$.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §1 (p. 4), the claim following the invocation of Sylvester–Gallai.
