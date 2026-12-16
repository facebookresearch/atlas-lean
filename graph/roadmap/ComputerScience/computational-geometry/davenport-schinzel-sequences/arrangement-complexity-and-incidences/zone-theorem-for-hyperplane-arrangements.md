# Zone theorem for hyperplane arrangements

In an arrangement of n hyperplanes in fixed dimension d, the cells met by an additional hyperplane have, together with all their faces, total complexity n to the power d minus one.

**Theorem (Edelsbrunner, Seidel and Sharir, 1993).** Let $d \ge 2$ be fixed, let $H$ be a set of $n \ge 1$ distinct hyperplanes in $\mathbb{R}^d$, and let $h \notin H$ be a hyperplane. A *cell* of $\mathcal{A}(H)$ is a connected component of $\mathbb{R}^d \setminus \bigcup H$, an open set. The *zone* of $h$ is the set of cells $C$ with $C \cap h \ne \emptyset$. For a cell $C$ let $\phi(C)$ be the number of faces of $\mathcal{A}(H)$, of all dimensions $0, \dots, d - 1$, contained in the closure of $C$. Then the sum of $\phi(C)$ over the cells of the zone is at most $c_d\, n^{d-1}$, with $c_d$ depending only on $d$. No general-position assumption on $H$ or $h$ is needed.

Cells that $h$ touches only on their boundary, for instance through a vertex, are not in the zone as defined. The same $O(n^{d-1})$ bound holds if they are included. Every such cell meets one of the two translates of $h$ at a sufficiently small distance $\varepsilon$ on either side, with $\varepsilon$ chosen so that neither translate belongs to $H$, and the theorem applies to each translate.

## Expansion

The proof is by induction on $d$ (and on $n$). Remove a hyperplane $g \in H$, apply induction, and count how the zone complexity changes when $g$ is added back. New faces either split old ones or lie on $g$, and those on $g$ belong to a zone in the $(d - 1)$-dimensional arrangement induced on $g$, which is bounded inductively. Averaging over the choice of $g$, and counting faces of each dimension by how they border the zone, yields a recurrence whose solution is $O(n^{d-1})$. The argument also applies to arrangements of pseudohyperplanes.

Key unstated prerequisites needed before this node is ready for formalization:

- Faces of all dimensions of a hyperplane arrangement and their incidence with cells
- The zone theorem for line arrangements as the base case
- Averaging (backwards analysis) over the removed hyperplane and the induced arrangement on it

## Depends on

- [Zone theorem for line arrangements](../../arrangements-and-duality/zone-theorem-for-line-arrangements.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Proof depends on

- [Zone theorem for line arrangements](../../arrangements-and-duality/zone-theorem-for-line-arrangements.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Sources

- H. Edelsbrunner, R. Seidel and M. Sharir, "On the zone theorem for hyperplane arrangements", *SIAM Journal on Computing* 22(2) (1993), 418–429, [https://doi.org/10.1137/0222031](https://doi.org/10.1137/0222031) (main theorem, stated in the abstract).
