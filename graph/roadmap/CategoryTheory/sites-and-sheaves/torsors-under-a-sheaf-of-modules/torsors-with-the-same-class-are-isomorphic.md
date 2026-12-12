# Torsors with the same class are isomorphic

Let $(\mathcal{C}, J)$ be a site, $R$ a ring and $M$ a sheaf of $R$-modules, with the hypotheses of
[The class of a torsor](../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md),
and for a short exact sequence $0 \to M \to E \to R \to 0$, with $R$ the constant sheaf, let $P_E$ be
the $M$-torsor of the sections of $E$ mapping to $1$, as in
[The torsor of sections of an extension mapping to one](torsor-of-sections-mapping-to-one.md).

1. A morphism of short exact sequences $E \to E'$ of $R$ by $M$ that is the identity on $M$ and on
   $R$ restricts to an isomorphism of $M$-torsors $P_E \to P_{E'}$.
2. Two $M$-torsors $P$ and $P'$ with $[P] = [P'] \in \operatorname{Ext}^1(R, M)$ are isomorphic.

For item 2, the extensions $E_P$ and $E_{P'}$ attached to $P$ and $P'$ have the same class, so there
is a morphism $E_P \to E_{P'}$ that is the identity on $M$ and on $R$, and item 1 gives
$P \cong P_{E_P} \cong P_{E_{P'}} \cong P'$.

## Depends on

- [The torsor of sections of an extension mapping to one](torsor-of-sections-mapping-to-one.md), for
  $P_E$ and $P \cong P_{E_P}$
- [The class of a torsor](../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md),
  for $[P]$

## Proof depends on

- [Rel of ext Class eq](../../homological-algebra/resolutions-and-derived-functors/classification-of-short-exact-extensions-by-ext/rel-of-ext-class-eq.md),
  for the morphism of extensions with the same class
- [Morphisms of torsors and trivial torsors](../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/torsors-and-first-etale-cohomology/morphisms-of-torsors-and-trivial-torsors.md),
  for morphisms of torsors being isomorphisms

## Sources

- The Stacks Project, Lemma 21.4.3 (Tag 03AJ), <https://stacks.math.columbia.edu/tag/03AJ>: the
  bijection between isomorphism classes of torsors and first cohomology, whose proof leaves out the
  check that its two constructions are mutually inverse; item 2 is the injectivity half of that
  check, in the form with $\operatorname{Ext}^1(R, M)$.
