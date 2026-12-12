# Torsors and first cohomology: the first cohomology form

Let $(\mathcal{C}, J)$ be a site, $R$ a ring and $M$ a sheaf of $R$-modules, with the hypotheses of
[The class of a torsor](class-of-a-torsor.md), and write $H^1(\mathcal{C}, M)$ for the first
cohomology of $M$ in sheaves of $R$-modules, as in
[Ext¹ of the constant sheaf and first cohomology](../../../../CategoryTheory/sites-and-sheaves/ext-one-of-the-constant-sheaf-and-first-cohomology.md).
Sending an $M$-torsor $P$ to the image of $1 \in \Gamma(\mathcal{C}, R)$ under the boundary map of
the short exact sequence $0 \to M \to E_P \to R \to 0$ attached to it is a bijection from the set of
isomorphism classes of $M$-torsors onto $H^1(\mathcal{C}, M)$, and the trivial torsor goes to $0$.
For $R = \mathbb{Z}$ this is the canonical bijection between the isomorphism classes of torsors
under an abelian sheaf and its first cohomology.

The map is the composite of the bijection $P \mapsto [P]$ onto $\operatorname{Ext}^1(R, M)$ of
[Torsors and first cohomology](torsors-and-first-cohomology.md) with the bijection
$\operatorname{Ext}^1(R, M) \to H^1(\mathcal{C}, M)$ that sends an extension to the image of $1$
under its boundary map, applied to the extension $E_P$, whose class is $[P]$.

## Depends on

- [The class of a torsor](class-of-a-torsor.md), for the extension $E_P$ and its hypotheses
- [Ext¹ of the constant sheaf and first cohomology](../../../../CategoryTheory/sites-and-sheaves/ext-one-of-the-constant-sheaf-and-first-cohomology.md),
  for $H^1(\mathcal{C}, M)$

## Proof depends on

- [Torsors and first cohomology](torsors-and-first-cohomology.md), for the bijection onto
  $\operatorname{Ext}^1(R, M)$
- [Ext¹ of the constant sheaf and first cohomology](../../../../CategoryTheory/sites-and-sheaves/ext-one-of-the-constant-sheaf-and-first-cohomology.md),
  for the bijection $\operatorname{Ext}^1(R, M) \to H^1(\mathcal{C}, M)$

## Sources

- The Stacks Project, Lemma 21.4.3 (Tag 03AJ), <https://stacks.math.columbia.edu/tag/03AJ>: for an
  abelian sheaf $\mathcal{H}$ on a site, the canonical bijection between the isomorphism classes of
  $\mathcal{H}$-torsors and $H^1(\mathcal{C}, \mathcal{H})$, which sends a torsor to the image of
  $1$ under the boundary map of its pushout extension; the case $R = \mathbb{Z}$.
- The Stacks Project, Lemma 21.5.1 (Tag 03F1), <https://stacks.math.columbia.edu/tag/03F1>: the
  bijection from $\operatorname{Ext}^1$ of $\mathcal{O}$ by $\mathcal{F}$ to
  $H^1(\mathcal{C}, \mathcal{F})$ sending an extension to the image of $1$.
