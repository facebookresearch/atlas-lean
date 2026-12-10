# Klein correspondence for complexified Minkowski space

**Theorem.** The twistors incident with a point $x$ of complexified Minkowski space form a projective line $L_x$ in $\mathbb{PT}$. Then $x \mapsto L_x$ is a bijection onto the lines of $\mathbb{PT}$ that do not meet the line $I$ at infinity, and $L_x \cap L_y \neq \emptyset$ if and only if $x - y$ is null.

Notation and conventions are those of [twistor space and the incidence relation](twistor-space-and-incidence.md). For $x \in \mathbb{CM}$ let

$$
V_x = \{ (i x^{AA'} \pi_{A'}, \pi_{A'}) : \pi \in \mathbb{C}^2 \} \subset \mathbb{T}, \qquad L_x = \mathbb{P}(V_x) \subset \mathbb{PT}.
$$

1. $V_x$ is a two-dimensional subspace with $V_x \cap \{\pi = 0\} = 0$, so $L_x$ is a projective line disjoint from $I$.
2. Every two-dimensional subspace $V \subset \mathbb{T}$ with $V \cap \{\pi = 0\} = 0$ equals $V_x$ for exactly one $x \in \mathbb{CM}$.
3. For $x, y \in \mathbb{CM}$, the lines $L_x$ and $L_y$ meet if and only if $\det(x^{AA'} - y^{AA'}) = 0$, and $L_x = L_y$ if and only if $x = y$.

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [Incidence is a relation between points of `ℂ𝕄` and points of `ℙ𝕋`](twistor-incident-smul-iff-and-proj-twist.md)
- [The line at infinity of projective twistor space](twistor-line-at-infinity-eq-projective-l.md)

## Proof depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [Incidence is a relation between points of `ℂ𝕄` and points of `ℙ𝕋`](twistor-incident-smul-iff-and-proj-twist.md)
- [The line at infinity of projective twistor space](twistor-line-at-infinity-eq-projective-l.md)

## Expansion

Part 1 is immediate from the parametrization by $\pi$. For part 2, a subspace $V$ of dimension two meeting $\{\pi = 0\}$ trivially projects isomorphically onto the $\pi$-coordinates, so it is the graph of a unique linear map $\pi \mapsto \omega$, which is $\pi \mapsto i x \pi$ for a unique matrix $x$. For part 3, $L_x \cap L_y \neq \emptyset$ means that some $\pi \neq 0$ has $x \pi = y \pi$, that is, $x - y$ is singular. The case $\det(x - y) = 0$ with $x \neq y$ gives lines meeting in exactly one point.

Allowing all lines of $\mathbb{PT}$, the Plücker embedding identifies the Grassmannian of two-planes in $\mathbb{C}^4$ with the Klein quadric in $\mathbb{CP}^5$; this quadric is compactified complexified Minkowski space, and the lines meeting $I$ are its points at infinity. Its real form is the projective null quadric of [conformal compactification](../conformal-infinity-and-cosmology/compactified-minkowski-space.md).

## Sources

- R. Penrose, "Twistor algebra", Journal of Mathematical Physics 8 (1967), 345–366. https://doi.org/10.1063/1.1705200
- R. S. Ward and R. O. Wells, Jr., *Twistor Geometry and Field Theory*, Cambridge University Press, 1990, Chapter 1. https://doi.org/10.1017/CBO9780511524493
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
- M. Atiyah, M. Dunajski and L. J. Mason, "Twistor theory at fifty: from contour integrals to twistor strings", Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, Section 2.1 (lines, incidence and null separation). https://doi.org/10.1098/rspa.2017.0530
