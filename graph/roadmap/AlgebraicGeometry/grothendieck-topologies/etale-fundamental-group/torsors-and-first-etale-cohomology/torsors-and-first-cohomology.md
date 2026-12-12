# Torsors and first cohomology

Let $(\mathcal{C}, J)$ be a site, $R$ a ring and $M$ a sheaf of $R$-modules, with the hypotheses of
[The class of a torsor](class-of-a-torsor.md). Taking the class of a torsor,
$P \mapsto [P] \in \operatorname{Ext}^1(R, M)$, with $R$ the constant sheaf, is a bijection from the
set of isomorphism classes of $M$-torsors onto $\operatorname{Ext}^1(R, M)$. The trivial torsor goes
to $0$.

The map is well defined on isomorphism classes by [The class of a torsor](class-of-a-torsor.md),
item 1. It is injective by
[Torsors with the same class are isomorphic](../../../../CategoryTheory/sites-and-sheaves/torsors-under-a-sheaf-of-modules/torsors-with-the-same-class-are-isomorphic.md).
It is surjective: every class in $\operatorname{Ext}^1(R, M)$ is the class of a short exact sequence
$0 \to M \to E \to R \to 0$, and that class is $[P_E]$, for the torsor $P_E$ of the sections of $E$
mapping to $1$
([The torsor of sections of an extension mapping to one](../../../../CategoryTheory/sites-and-sheaves/torsors-under-a-sheaf-of-modules/torsor-of-sections-mapping-to-one.md)).
The trivial torsor has a global section, so its attached extension splits and its class is $0$.

## Depends on

- [The class of a torsor](class-of-a-torsor.md), for $[P]$
- [Morphisms of torsors and trivial torsors](morphisms-of-torsors-and-trivial-torsors.md), for the
  trivial torsor and isomorphisms of torsors

## Proof depends on

- [Torsors with the same class are isomorphic](../../../../CategoryTheory/sites-and-sheaves/torsors-under-a-sheaf-of-modules/torsors-with-the-same-class-are-isomorphic.md),
  for injectivity
- [The torsor of sections of an extension mapping to one](../../../../CategoryTheory/sites-and-sheaves/torsors-under-a-sheaf-of-modules/torsor-of-sections-mapping-to-one.md),
  for the torsor $P_E$ with class the class of $E$
- [Ext Class surjective](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/short-exact-representatives-of-ext/ext-class-surjective.md),
  for every class in $\operatorname{Ext}^1(R, M)$ being the class of a short exact sequence

## Sources

- The Stacks Project, Lemma 21.4.3 (Tag 03AJ), <https://stacks.math.columbia.edu/tag/03AJ>: for an
  abelian sheaf $\mathcal{H}$ on a site, the canonical bijection between the isomorphism classes of
  $\mathcal{H}$-torsors and $H^1(\mathcal{C}, \mathcal{H})$, and its proof (the extension attached
  to a torsor, and conversely the torsor of the sections mapping to a given global section). Section
  21.4 treats abelian sheaves, the case $R = \mathbb{Z}$; the form with
  $\operatorname{Ext}^1(R, M)$ is the one stated here.
