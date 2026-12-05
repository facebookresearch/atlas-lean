# The general linear group in a matrix KL algebra

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

For $n\ge1$, $GL(n,R)=M_n(R)^\times$ is enveloped by the matrix KL algebra.
Its tangent module at the identity is $M_n(R)$ via $X\mapsto(d\mapsto1+dX)$,
and the tangent bracket is the matrix commutator $XY-YX$.
Since a matrix is invertible exactly when its determinant is, $GL(n,R)$ is the
pullback of the open inclusion $\mathrm{Inv}(R)\subseteq R$ along $\det$. It is
an open subobject of $M_n(R)\cong R^{n^2}$, so with its identity chart it is an
$n^2$-dimensional manifold; infinitesimal linearity and Property W are the
manifold instances ML1 and ML2.

## Depends on

- [Matrix KL algebras](matrix-kl-algebra.md)
- [Enveloping KL algebras of groups](../../groups-and-their-lie-algebras/enveloping-kl-algebra.md)
- [The Lie algebra of a microlinear group](../../groups-and-their-lie-algebras/lie-algebra-of-a-group.md)
- [Kock manifolds have Property W](../../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/manifolds-have-property-w.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-of-manifolds.md)
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Étaleness notions and open inclusions](../../../synthetic-differential-topology/open-inclusions-and-manifolds/etaleness-notion.md)

## Proof depends on

- [Principal parts and logarithms preserve commutators](../../groups-and-their-lie-algebras/principal-part-commutators.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §6.10 (‘Examples of enveloping algebras and enveloping algebra bundles’);
  the treatment of general linear group in a matrix kl algebra.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Combinatorics of curvature, and the Bianchi identity*,
  Theory and Applications of Categories 2(7) (1996), 69–89, §2, Proposition 2.1 (finite-dimensional $GL(V)$).
  [Published article](https://users-math.au.dk/kock/CCBI.pdf).
  Related finite-dimensional Lie-group or vector-bundle case, not a general KL envelope.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Example 6.10.1. These are locators in that beta, not in the printed edition.
