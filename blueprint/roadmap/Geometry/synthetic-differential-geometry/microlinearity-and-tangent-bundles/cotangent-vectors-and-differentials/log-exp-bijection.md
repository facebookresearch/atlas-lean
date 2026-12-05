# The log–exp bijection between first neighbours and tangent vectors

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold and $x\in M$; the tangent space $T_x(M)$ is a finite-dimensional vector space,
with first-order part $D(T_x(M))$.

1. The logarithm is a bijection $\log_x:\mathfrak M(x)\to D(T_x(M))$; its inverse $\exp_x$ satisfies
   $\exp_x(d\cdot t)=t(d)$, and so $d\cdot t=\log_x(t(d))$, for $t\in T_x(M)$ and $d\in D$.
2. The logarithm is natural: $\log_{f(x)}(f(y))=T(f)(\log_x(y))$ for every map $f:M\to N$ of
   manifolds, and the maps $\log_x$ form an isomorphism $M_{(1)}\cong D(T(M))$ of bundles over $M$,
   natural in $M$.

## Depends on

- [The logarithm of a neighbour](logarithm-of-a-neighbour.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../tangent-bundles/tangent-spaces-of-manifolds.md)
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)

## Proof depends on

- [The principal part of the logarithm in coordinates](principal-part-of-the-logarithm.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.3, Theorem 4.3.2, (4.3.2)–(4.3.6) (the naturality (4.3.4) applied to maps of manifolds), and the isomorphism of bundles $M_{(1)}\cong D(T(M))$. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
