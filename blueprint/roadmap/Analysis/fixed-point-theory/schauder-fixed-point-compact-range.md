# Schauder fixed point for a compact-range map

For a real Banach space E, a nonempty closed convex C⊂E and continuous F:C→C with F(C)
contained in a compact K⊂C, F has a fixed point in K.

## Proof sketch

Cover the compact image by finitely many small balls and use continuous distance weights
to approximate f by a map through the simplex of the chosen image vertices. On that
finite simplex the weight map composed with the convex vertex map has a Brouwer fixed
point; its convex image gives an approximate fixed point of f. Compactness of the image
gives a convergent subnet/sequence of these approximate points and continuity gives a
true fixed point.

## Depends on

## Proof depends on

- [Brouwer's fixed-point theorem for simplices with any finite vertex set](../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Exercise 6.26 and its four-step proof, printed pp. 179–180.
