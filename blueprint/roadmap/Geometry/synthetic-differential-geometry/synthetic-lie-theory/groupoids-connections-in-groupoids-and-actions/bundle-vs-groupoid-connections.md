# Bundle connections are connections in the gauge groupoid

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold and $E\to M$ a bundle. Bundle transports
$P_{yx}:E_x\to E_y$ with $P_{xx}=\mathrm{id}$ and $P_{xy}=P_{yx}^{-1}$
correspond bijectively to connections in $S(E\to M)$ by
$\nabla(x,y)=P_{yx}$. The inverse evaluates each arrow on fibre elements.
Flatness corresponds to $P_{zy}\circ P_{yx}=P_{zx}$ on infinitesimal
triangles.

For vector bundles, linear transports correspond to connections in
$GL(E\to M)$. This fibre-isomorphism groupoid is distinct from its gauge
group bundle, which contains only automorphisms within each fixed fibre.
The title's gauge groupoid means this isomorphism groupoid. There is no
such bijection for arbitrary identity-only transports lacking inverses.

## Depends on

- [Bundle connections](../../connections-and-metric-geometry/bundle-connections-and-curvature/bundle-connection.md)
- [Connections in a groupoid](connection-in-a-groupoid.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, Proposition 5.2.10 and its proof; §5.1 for the fibre-isomorphism groupoid.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
