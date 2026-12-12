# Minimum-facet separator of two nested polyhedra

Let $P$ and $Q$ be polyhedra in $\mathbb{R}^3$ with $Q$ nested inside $P$, and let $n = \lvert P \rvert + \lvert Q \rvert$ be their total number of
facets. A *separator* of $P$ and $Q$ is a polyhedron $K$ with $Q \subset K \subset P$; its *facet complexity* $\lvert K \rvert$ is its number of
facets. A *minimum separator* $M$ is a separator of least facet complexity. For a function $f$, a separator $K$ is an
*$f(n)$-approximation* of a minimum separator if $\lvert K \rvert / \lvert M \rvert \le f(n)$.

The geometric tolerance is fixed by the pair: a separator lies between $Q$ and $P$, and the approximation factor $f(n)$
compares only its number of facets with the least possible number.

## Sources

- J. S. B. Mitchell and S. Suri, "Separation and approximation of polyhedral objects", *Comput. Geom.* 5 (1995), 95–114, <https://doi.org/10.1016/0925-7721(95)00006-U>, read in the copy <https://sites.cs.ucsb.edu/~suri/cs235/Rlist/MitchellSuri.pdf>: Sec. 1.1, p. 97 (separating families, separators and minimum separators), and Sec. 3, p. 104 (a separator of $P$
  and $Q$ is a polyhedron $K$ with $Q \subset K \subset P$; minimum separators; $f(n)$-approximations, with $n = \lvert P \rvert + \lvert Q \rvert$).
