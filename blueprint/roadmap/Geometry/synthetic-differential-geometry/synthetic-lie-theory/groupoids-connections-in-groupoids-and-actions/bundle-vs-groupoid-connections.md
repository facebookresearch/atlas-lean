# Bundle connections are connections in the gauge groupoid

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

Let $M$ be a manifold and $E\to M$ a bundle. Bundle transports
$P_{yx}:E_x\to E_y$ with $P_{xx}=\mathrm{id}$ and $P_{xy}=P_{yx}^{-1}$
correspond bijectively to connections in $S(E\to M)$ by
$\nabla(x,y)=P_{yx}$. The inverse evaluates each fibre-isomorphism arrow.
Flatness corresponds to $P_{zy}\circ P_{yx}=P_{zx}$ on infinitesimal triangles.

For KL vector bundles, linear transports correspond to connections in
$GL(E\to M)$. This is the fibre-isomorphism groupoid, distinct from its gauge
bundle of automorphisms within each fibre. The title's gauge groupoid means
the isomorphism groupoid. Identity-only transports without inverses do not
satisfy this correspondence.

## Depends on

- [Bundle connections](../../connections-and-metric-geometry/bundle-connections-and-curvature/bundle-connection.md)
- [Connections in a groupoid](connection-in-a-groupoid.md)
- [The groupoid of fibre isomorphisms](../../../../CategoryTheory/regular-and-extensive-categories/groupoid-actions-and-bundles/fibre-isomorphism-groupoid.md)
- [The groupoid of linear fibre isomorphisms](linear-fibre-groupoid.md)
- [The gauge group bundle of an internal groupoid](../../../../CategoryTheory/regular-and-extensive-categories/groupoid-actions-and-bundles/gauge-group-bundle.md)
- [Vector bundles](../../microlinearity-and-tangent-bundles/tangent-bundles/vector-bundle.md)
- [Linear connections on internal module bundles](../../connections-and-metric-geometry/bundle-connections-and-curvature/definitions/linear-bundle-connection.md)
- [Flat bundle connections](../../connections-and-metric-geometry/bundle-connections-and-curvature/definitions/flat-bundle-connection.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §5.2 (‘Connections in groupoids’); §5.1 (‘Groupoids’);
  the treatment of bundle connections are connections in the gauge groupoid.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Synthetic reasoning in differential geometry*,
  Revista Colombiana de Matemáticas 20 (1986), 129–146, §1, printed pp.129–137.
  [Published article](https://tildeweb.au.dk/au76680/SRDG.pdf).
  Related algebraic construction, interpreted internally in the source's topos.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Proposition 5.2.10; Example 5.1.2 for fibre-isomorphism and linear groupoids. These are locators in that beta, not in the printed edition.
