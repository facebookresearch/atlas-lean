# Inscribed discs and curvature bounds in a Jordan region

A bound on how sharply a simple loop bends forces room for a disc somewhere inside, not necessarily at a prescribed boundary point. A *simple smooth loop* here is a smooth regular arc on $[a,b]$, $a<b$, returning to its initial position and otherwise injective on $[a,b)$. Its endpoint tangents need not agree. Write $D$ for the closure of the bounded component of its complement. A smooth *closed curve*, by contrast, is smooth and regular on the parameter circle.

## Expansion

- Orient the loop with $D$ to the left. At a smooth point $p$ off the base, the closed discs in $D$ tangent there have centres $p+rN$ and form a nested family with a greatest radius $r_p>0$. If $1/r_p>k(p)$, the largest such disc touches the loop at a second point: strict local comparison would otherwise permit a larger disc at the same base point of tangency.
- Somewhere other than the loop base, the osculating circle bounds a disc contained in $D$. If no inner osculating disc exists off the base, the largest internally tangent disc at each such point has a second contact. Taking midpoints of successively shorter return-contact arcs would force a second contact of the limiting incircle into every such arc, hence to coincide with its point of tangency.
- If $|k|\le1$ on the interval, $D$ contains a closed unit disc (its interior lies in the Jordan interior). The osculating disc at an inner supporting contact has radius at least one. This existence statement does not say that an arbitrary locally trapped disc can be enlarged continuously to that size.
- For a smooth regular loop in a closed unit disc, not necessarily simple, $|k|\ge1$ somewhere. The same bound holds in a closed strip of width two for a smooth closed curve or an interval loop, and in a closed triangle of inradius one for a smooth closed curve.
- Suppose two distinct embedded circular arcs of signed curvature $+1$ run from $x$ to $y$, with different lengths and otherwise disjoint. A smooth regular arc lying in the closed region they enclose, with both endpoints on the shorter circular arc, attains $|k|\ge1$.
- Let $F$ be a closed Jordan region of inradius $R>0$, the largest radius of a disc it contains. Any smooth regular closed plane curve in $F$ has some $|k|\ge 1/R$; it need not be the boundary of $F$ or itself be simple.
- If $\partial D$ is a smooth regular simple closed curve with $|k|\le1$, its interior contains two disjoint **open** unit discs if and only if $\operatorname{diam}(\partial D)\ge4$. The endpoint value four is included. The closures may touch one another and may meet $\partial D$: a round disc of radius two realises the threshold.

## Depends on

- [Comparing two branches on one side of a tangent](side-of-contact.md)
- [The circle of contact and its radius](offsets-and-centres.md)
- [Inradius as a supremum of radii of inscribed discs](../../convex-geometry/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/inradius.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§1C–D, pp. 12–13 (parameter conventions); §7C, Exs. 7.5–7.8, pp. 66–67; §7E, Theorem 7.14, Lemma 7.15, Ex. 7.16, pp. 69–71; §7F, Ex. 7.22, pp. 72–73; semisolutions pp. 192–193.
