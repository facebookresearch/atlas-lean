# Reidemeister moves and Reidemeister's theorem

Two regular planar diagrams represent ambient-isotopic smooth oriented links in $\mathbb{R}^3$ if and only if they are connected by planar isotopy and a finite sequence of local Reidemeister moves of types I, II, and III.

Let $D_1$ and $D_2$ be oriented link diagrams obtained from regular projections of smooth $n$-component oriented links $L_1, L_2$ in $\mathbb{R}^3$. The three local *Reidemeister moves* modify a diagram inside a closed disk $B \subset \mathbb{R}^2$ while keeping the exterior fixed:

- **Type I (R1):** adding or removing a single loop with one crossing (either positive or negative) on an arc, changing $c(D)$ by $\pm 1$ and $w(D)$ by $\pm 1$.
- **Type II (R2):** sliding one arc completely over another arc to create or cancel a pair of adjacent crossings of opposite signs, changing $c(D)$ by $\pm 2$ and preserving $w(D)$.
- **Type III (R3):** sliding an arc across a crossing between two other arcs so that the highest strand remains over both and the lowest remains under both, preserving $c(D)$, $n_+(D)$, $n_-(D)$, and $w(D)$.

**Theorem (Reidemeister 1927; Alexander-Briggs 1926).** The links $L_1$ and $L_2$ are smoothly ambient isotopic as oriented links in $\mathbb{R}^3$ if and only if $D_1$ and $D_2$ are related by an orientation-preserving planar isotopy of $\mathbb{R}^2$ and a finite sequence of oriented Reidemeister moves R1, R2, and R3. Moreover, two diagrams are *regularly isotopic* if they are related by planar isotopy and moves R2 and R3 alone.

## Depends on

- [Oriented link diagram, crossing sign, and writhe](oriented-link-diagram-and-crossing-sign.md)
- [Parametrized link](../knots-links-and-ambient-isotopy/parametrized-link.md)
- [Isotopy of parametrized links](../knots-links-and-ambient-isotopy/isotopic-2.md)
- [Regular projections](../knot-diagrams/is-regular-projection.md)

## Proof depends on

- [Oriented link diagram, crossing sign, and writhe](oriented-link-diagram-and-crossing-sign.md)
- [Isotopy of parametrized links](../knots-links-and-ambient-isotopy/isotopic-2.md)

## Expansion

Decompose into: (1) piecewise-linear approximation of smooth ambient isotopy preserving regular projections up to isotopy (linking `has-smooth-representative.md`); (2) equivalence between PL ambient isotopy and finite sequences of elementary $\Delta$-moves on spatial polygons; (3) general-position projection of a single $\Delta$-move into $\mathbb{R}^2$ avoiding triple points and non-transverse tangencies except at finitely many codimension-one instants; and (4) classification of codimension-one projection singularities into local R1 (cusp), R2 (tangency), and R3 (triple point) moves, together with the generating set of oriented R1/R2/R3 variants.

## Sources

- K. Reidemeister, *Elementare Begründung der Knotentheorie*, Abh. Math. Sem. Univ. Hamburg 5 (1927), 24-32, [doi:10.1007/BF02952507](https://doi.org/10.1007/BF02952507).
- J. W. Alexander and G. B. Briggs, *On types of knotted curves*, Ann. of Math. (2) 28 (1926/27), no. 1-4, 562-586, [doi:10.2307/1968399](https://doi.org/10.2307/1968399).
- G. Burde, H. Zieschang, and M. Heusener, *Knots*, 3rd ed., De Gruyter Studies in Mathematics 5 (2014), Chapter 1, Theorem 1.7, [doi:10.1515/9783110270785](https://doi.org/10.1515/9783110270785).
