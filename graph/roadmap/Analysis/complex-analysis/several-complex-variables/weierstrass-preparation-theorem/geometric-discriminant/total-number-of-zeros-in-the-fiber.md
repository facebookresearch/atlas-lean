# Constancy of the total zero count when zeros cannot escape the bounded fiber

Let $U'\subseteq\mathbb C^{n-1}$ be a domain, $D\subseteq\mathbb C$ a bounded domain, and $f$ holomorphic on $U'\times D$. Assume the zero set is nonempty and has no limit point on $U'\times\partial D$. Then every slice $w\mapsto f(z',w)$ has finitely many zeros in $D$, and the sum of their orders is the same positive integer $N$ for every $z'\in U'$. No boundary values for $f$ are prescribed. The condition on limit points is in the product: it also excludes roots tending to the fiber boundary as the base parameter varies toward a point of $U'$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Multiplicity of a root of $f = w$](../../../entire-functions/tur-n-s-three-value-problem/root-mult.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): boundedness gives compactness of the closed fiber. The no-boundary-accumulation hypothesis excludes an identically zero fiber and keeps all nearby roots in a compact subset of its interior.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../../cauchy-theory/finite-zeros-in-ball-of-not-identically.md): one-variable isolated zeros are finite on this compact subset, using finitely many small interior discs.
- [Argument principle on a closed disc, with an integrability hypothesis](../../../cauchy-theory/argument-principle/argument-principle-closed-ball.md): take disjoint interior circles enclosing the zeros; their integer contour counts are continuous for nearby parameters, and no new zeros can enter away from them. Local constancy on the connected base gives a single total.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.3, hypotheses and first step in the proof of Theorem 6.3.3, p. 178; Figure 6.4 and the argument establishing constancy of the multiplicity count.
