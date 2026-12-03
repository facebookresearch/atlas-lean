# Schauder fixed point for a compact-range map

Let $E$ be a real Banach space, $C\subseteq E$ nonempty, closed and convex,
and $F:C\to C$ continuous. If $F(C)\subseteq K$ for a compact set $K\subseteq C$,
then $F$ has a fixed point in $K$.

## Proof sketch

Choose finitely many vertices $y_i\in F(C)$ covering the compact image
at distance $\varepsilon$. Continuous distance weights yield a map from $C$ to
the finite probability simplex and the convex vertex map returns to $C$.
Brouwer applied to their composite on the simplex gives $x_\varepsilon\in C$
with $\|x_\varepsilon-F(x_\varepsilon)\|\le\varepsilon$.
The points $F(x_\varepsilon)$ lie in $K$; a convergent subsequence, together with
the vanishing error and continuity, gives a fixed point in $K$.

## Depends on

- [Normed vector spaces](../banach-spaces/normed-spaces/normed-space.md)
- [Complete spaces](../../Topology/uniform-spaces/complete-space.md)
- [Closed sets](../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Convex sets](../../Geometry/convex-geometry/convex-set.md)
- [Compact spaces](../../Topology/topological-spaces/compact-space.md)
- [Continuous maps](../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Brouwer's fixed-point theorem for simplices with any finite vertex set](../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Exercise 6.26 and its four-step proof, printed pp. 179–180.
