# Groupoids over a manifold

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

A **groupoid over a manifold $M$** is an internal groupoid
$\Phi\rightrightarrows M$ whose object of objects is $M$. The arrow object
need not be a manifold or microlinear unless specified separately. Write
$\Phi(x,y)$ for its arrows $x\to y$ and use diagrammatic composition.
Its gauge group bundle has fibre $\Phi(x,x)$; an arrow transports vertex
groups by conjugation.

For a bundle $E\to M$, the fibre-isomorphism groupoid $S(E\to M)$ has arrows
$x\to y$ the isomorphisms $E_x\to E_y$; its linear subgroupoid is $GL(E\to M)$
when $E$ is a vector bundle. The order-$k$ jet groupoid $\Pi^{(k)}(M)$ has
arrows the invertible base-point-preserving maps $M_k(x)\to M_k(y)$.
Restriction gives $\Pi^{(l)}(M)\to\Pi^{(k)}(M)$ for $l\ge k$, and
$\Pi^{(1)}(M)\cong GL(TM\to M)$ via the tangent linear part.

## Depends on

- [Internal groupoids](../../../../CategoryTheory/regular-and-extensive-categories/internal-groupoids.md)
- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [k-jets](../../jets-and-differential-operators/jets-and-jet-bundles/k-jet.md)

## Proof depends on

- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §5.1, its examples and (5.1.1); Theorem 4.3.4.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
