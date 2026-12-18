# Each component of an open polynomial lemniscate has a zero

Let $P$ be a nonconstant complex polynomial and let $c>0$. Every connected component of $\{z\in\mathbb C:|P(z)|<c\}$ contains a zero of $P$.

## Depends on

- [Strict sublevel set of a complex polynomial](convexity-of-lemniscate-components-erdos-problem/strict-sublevel-set.md): the inequality is strict, and the positive threshold need not be one.
- [Connected components of a planar set](convexity-of-lemniscate-components-erdos-problem/components-in.md): the claim is about each maximal connected subset separately, even if the lemniscate is disconnected.

## Proof depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): if $P$ has degree $d\ge1$ and leading coefficient $a_d$, then $P(z)/z^d\to a_d\ne0$ as $|z|\to\infty$. Consequently the strict sublevel set is bounded. It is open by continuity of $P$.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): fix a component $C$. Any disc in the sublevel set that meets $C$ lies in $C$, since its union with $C$ is connected. Thus $C$ is open. At a boundary point $b$ of $C$, continuity gives $|P(b)|\le c$. Strict inequality would give a disc about $b$ in the sublevel set; that disc would meet $C$ and lie in it, contradicting $b\in\partial C$. Hence $|P|=c$ on $\partial C$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md) and [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): $\overline C$ is compact, so $|P|$ has a minimum there. The minimum is less than $c$ because $C$ is nonempty, so it is attained inside $C$.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): if this minimum were positive, $1/P$ would be holomorphic on $C$ and would attain its maximum modulus there. It would therefore be constant on $C$. The bound [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md) rules this out: subtracting the constant value of $P$ would give a nonzero polynomial vanishing on an open disc. Thus the minimum is zero, as required.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=78), v1.10 (November 5, 2026), §3.3. The result is posed as an exercise in Exercise 3.3.22, p. 78. The polynomial growth at infinity used for boundedness is posed as an exercise in Exercise 1.3.9, printed p. 20. The constant-or-zero alternative for a holomorphic function of constant boundary modulus on a bounded domain is posed as an exercise in Exercise 3.3.20, printed p. 78; the reciprocal argument above proves the case needed here. The hint also points to Exercise 3.3.21, p. 78, but its closure formula for the entire strict sublevel set is not needed.
