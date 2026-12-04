# Déplacements in groupoids

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold and $\Phi\rightrightarrows M$ a groupoid, with source
$s$, target $t$, and identities $i$. A **deplacement at $x$** is
$\xi:D\to\Phi$ with $s\xi(d)=x$ and $\xi(0)=i(x)$. Such maps form a bundle
$A(\Phi)\to M$; its anchor is $t\circ\xi:D\to M$.
The following module and bracket statements additionally assume the full
generalized Kock–Lawvere axiom and that $\Phi$ is microlinear in the
Moerdijk–Reyes sense: it perceives every finite cocone of infinitesimal spaces
perceived by $R$ as a colimit as a colimit. Then each fibre is an $R$-submodule
of $T_{i(x)}\Phi$; if $M$ is also microlinear in this sense, the anchor is
fibrewise linear.

A section $X$ induces a source-vertical field
$\widetilde X(\phi,d)=\phi X(t(\phi),d)$. Write $\bar X=tX$. For two such
fields, put $n=\bar X(m,d_1)$, $p=\bar Y(n,d_2)$, $q=\bar X(p,-d_1)$.
Their bracket is characterized by
$$
[X,Y](m,d_1d_2)=X(m,d_1)Y(n,d_2)X(p,-d_1)Y(q,-d_2).
$$
The composite is the identity on both parameter axes; microlinearity gives
its unique factorization. The two composites
$X(m,d_1)Y(n,d_2)$ and $Y(m,d_2)X(\bar Y(m,d_2),d_1)$ agree on $D(2)$.
Their strong difference depends only on first section jets, giving
$J^1A(\Phi)\times_MJ^1A(\Phi)\to A(\Phi)$.
A bracket is asserted for fields or section jets, not for isolated fibre
elements without neighbourhood data.

## Depends on

- [Groupoids over a manifold](groupoid.md)
- [An object perceiving a cocone as a colimit](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/perceived-colimits.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [Tangent spaces of an infinitesimally linear object are modules](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-are-modules.md)
- [The jet bundle J^k E](../../jets-and-differential-operators/jets-and-jet-bundles/jet-bundle-of-a-bundle.md)

## Proof depends on

- [Lie bracket of vector fields](../../microlinearity-and-tangent-bundles/lie-bracket-of-vector-fields/lie-bracket-of-vector-fields.md)
- [Property W](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/property-w.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §5.5, Definition 5.5.1, the anchor, and (5.5.1)–(5.5.4).
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*,
  Springer, 1991, §V.1, Definition 1.1 and Propositions 1.3–1.4 for the microlinearity formulation.
  [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
