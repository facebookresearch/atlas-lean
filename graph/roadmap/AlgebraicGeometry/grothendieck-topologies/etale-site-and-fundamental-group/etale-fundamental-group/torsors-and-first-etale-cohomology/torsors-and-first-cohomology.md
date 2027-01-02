# Torsors and first cohomology

Let $(\mathcal{C}, J)$ be a site, $R$ a ring and $M$ a sheaf of $R$-modules, with the hypotheses of
[The class of a torsor](class-of-a-torsor.md). Taking the class of a torsor,
$P \mapsto [P] \in \operatorname{Ext}^1(R, M)$, with $R$ the constant sheaf, is a bijection from the
set of isomorphism classes of $M$-torsors onto $\operatorname{Ext}^1(R, M)$. The trivial torsor goes
to $0$. Through the bijection $\operatorname{Ext}^1(R, M) \cong H^1(\mathcal{C}, M)$ that sends an
extension $0 \to M \to E \to R \to 0$ to the image of $1 \in \Gamma(\mathcal{C}, R)$ under the
boundary map, this is, for $R = \mathbb{Z}$, Stacks' canonical bijection between the isomorphism
classes of torsors under an abelian sheaf and its first cohomology.

Surjectivity: for a short exact sequence $0 \to M \to E \to R \to 0$, the subsheaf of sets of $E$
of the sections mapping to $1$ is an $M$-torsor $P_E$, with $M$ acting by addition, whose class is
the class of the extension; and every torsor $P$ is isomorphic to $P_{E_P}$, for the extension $E_P$
attached to $P$. These two statements are the special case of surjectivity in which an extension
is given with an isomorphism of its quotient with $R$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the torsor $P_E$ of the sections of an extension $0 \to M \to E \to R \to 0$ mapping to $1$, its
  class, and the isomorphism $P \cong P_{E_P}$ (the construction of the inverse map in the proof of
  Stacks' Lemma 21.4.3, the subsheaf of sections mapping to a given global section), with every
  class in $\operatorname{Ext}^1(R, M)$ the class of an extension
  ([Ext Class surjective](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/short-exact-representatives-of-ext/ext-class-surjective.md));
- injectivity: two extensions of $R$ by $M$ with the same class are isomorphic through an
  isomorphism inducing the identities on $M$ and $R$
  ([Rel of ext Class eq](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/classification-of-short-exact-extensions-by-ext/rel-of-ext-class-eq.md)),
  and such an isomorphism restricts to an isomorphism of the torsors of sections mapping to $1$;
- the bijection $\operatorname{Ext}^1(R, M) \cong H^1(\mathcal{C}, M)$ of Stacks' Lemma 21.5.1 and
  its compatibility with the class of a torsor.

## Depends on

- [The class of a torsor](class-of-a-torsor.md), for $[P]$
- [Morphisms of torsors and trivial torsors](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/is-iso-and-nonempty-iso-trivial-iff.md), for the
  trivial torsor and isomorphisms of torsors

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 21.4.3 (Tag 03AJ) and its proof; Lemma 21.5.1 (Tag 03F1), the canonical bijection
  $\operatorname{Ext}^1_{\textit{Mod}(\mathcal{O})}(\mathcal{O}, \mathcal{F}) \to
  H^1(\mathcal{C}, \mathcal{F})$ sending an extension to the image of $1$. Section 21.4 treats
  abelian sheaves, the case $R = \mathbb{Z}$; Lemma 21.5.1 is stated for sheaves of modules.
