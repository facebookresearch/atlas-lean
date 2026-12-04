# Microlinear groups

Let $\mathcal E$ be a topos with a commutative ring object $R$ satisfying the
generalized Kock–Lawvere axiom for infinitesimal spaces cut out of $D_k(n)$
by finitely many polynomial equations. Put $D=\{d\in R:d^2=0\}$. All
constructions and identities are internal and uniform in parameters.

Call a subobject $S\subseteq D_k(n)$ containing $0$ an **infinitesimal space**
when it is cut out by finitely many polynomials $p_1,\dots,p_l$ of total
degree at most $k$; the axiom assumed here says that every map $S\to R$ is
the restriction of a polynomial of total degree at most $k$, unique modulo
the ideal $(p_1,\dots,p_l)$. An object $M$ is **microlinear** if every finite
cocone of infinitesimal spaces that $R$ perceives as a colimit is also
perceived as a colimit by $M$. A **microlinear group** is an internal group
$G$ whose underlying object is microlinear in this sense; its identity is $e$.

In particular $G$ is infinitesimally linear and has Property W, because $R$
perceives the cocones defining those properties as colimits. No finite
dimension, manifold atlas, associative-algebra embedding, or particular model
is required. This is the Moerdijk–Reyes formulation of microlinearity, with
internal polynomial equations, rather than Kock's formulation through finite
limits of Weil algebras; the pages of this topic use it throughout.

## Depends on

- [An object perceiving a cocone as a colimit](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/perceived-colimits.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [Group objects in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/group-objects/group-object.md)

## Proof depends on

- [Infinitesimally linear object](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)
- [Property W](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/property-w.md)

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*,
  Springer, 1991, §V.1, the generalized Kock–Lawvere axiom before Definition 1.1, Definition 1.1, the proofs of Propositions 1.3–1.4, and the definition of Lie monoids and groups before Theorem 1.6.
  [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
