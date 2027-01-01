# Delta-continuation of an algebraic branch at its dominant singularities

Let $f$ be an [algebraic holomorphic germ](algebraic-holomorphic-germ.md) at $0$, so that $P(z,f(z))=0$ near $0$ for a nonzero polynomial $P\in\mathbb C[z,y]$, taken irreducible over $\mathbb C$, as one always can (§VII.7, after Definition VII.6, p. 494), and suppose that the Taylor series of $f$ at $0$ has radius of convergence $\rho$ with $0<\rho<\infty$.

**Lemma.**

1. The [dominant singularities](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/dominant-singularity.md) of $f$ form a finite nonempty set $\{\xi_1,\ldots,\xi_r\}$ of points with $|\xi_j|=\rho$.
2. There is a [Delta domain](../transfer-theorems/transfer-in-delta-domains/delta-domain.md) $D$ at $1$ such that $f$ continues holomorphically to the indented disc $U=\bigcap_{j=1}^r\xi_jD$.
3. For each $j$ there are integers $m_j\ge1$ and $k_j$, complex numbers $c_{j,k}$ for $k\ge k_j$, and a holomorphic determination $t_j$ of $(z-\xi_j)^{1/m_j}$ on $U\cap\{|z-\xi_j|<\delta_j\}$ for some $\delta_j>0$, such that on that set the continuation of $f$ is the sum of the convergent series

    $$
    f(z)=\sum_{k\ge k_j}c_{j,k}\,t_j(z)^k .
    $$

    If $\xi_j$ is a pole of $f$, one may take $m_j=1$ and $k_j<0$; if $\xi_j$ is not a pole, then $m_j\ge2$.

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)
- [Dominant singularities of a Taylor series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/dominant-singularity.md)
- [Delta domains](../transfer-theorems/transfer-in-delta-domains/delta-domain.md)

## Proof depends on

- [Exceptional set of an algebraic relation](exceptional-set-of-a-polynomial-relation.md)
- [Continuation away from exceptional values](continuation-off-exceptional-values.md)
- [Newton–Puiseux expansion at an algebraic singularity](newton-puiseux-expansion-at-an-algebraic-singularity.md)
- [A singularity on the circle of convergence](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/boundary-singularity.md)

## Proof outline

The dominant singularities are points across which the Taylor series of $f$ does not extend holomorphically, so they lie in the exceptional set of $P$, which is finite (Lemma VII.4 and (78)); there is at least one because $\rho<\infty$. By Lemma VII.4, $f$ continues along every path from $0$ that avoids the exceptional set, and near each $\xi_j$ Theorem VII.7 gives the convergent Newton–Puiseux expansion on a disc about $\xi_j$ slit along a ray from $\xi_j$. Flajolet and Sedgewick conclude that these expansions "hold in indented discs of the type required in order to apply the formal translation mechanisms of singularity analysis" (§VII.7.2, p. 500). The conditions on $m_j$ at poles and at the other singularities are footnote 13 to Theorem VII.7, and the statement of Theorem VII.8.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §VII.7, the remark after Definition VII.6 that $P$ can be taken irreducible, printed p. 494; §VII.7.1, (78) and Lemma VII.4, printed pp. 495–496; Theorem VII.7 and footnote 13, printed p. 498; §VII.7.2, opening paragraph, printed p. 500, and Theorem VII.8, printed p. 501. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
