# Artin's representability theorem for fppf groupoids

Every stack in groupoids admitting a representable, surjective, flat, locally finitely presented morphism from an algebraic space is an algebraic stack; in particular, the quotient stack $[U/R]$ of any flat, locally finitely presented groupoid $(U, R, s, t, c)$ in algebraic spaces is an algebraic stack.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$.

**Theorem (Artin bootstrap theorem).**

1. Let $F \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of stacks in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. If $\mathcal{X}$ is representable by an algebraic space and $F$ is representable by algebraic spaces, surjective, flat, and locally of finite presentation, then $\mathcal{Y}$ is an algebraic stack over $S$ (it admits a surjective smooth morphism from a scheme).
2. (**Quotients of flat locally finitely presented groupoids**) Let $(U, R, s, t, c)$ be a groupoid in algebraic spaces over $S$ whose source and target morphisms $s, t \colon R \to U$ are flat and locally of finite presentation. Then the quotient stack $[U/R]$ is an algebraic stack over $S$.

This theorem is essential in positive characteristic, where finite flat non-smooth group schemes such as $\mu_p$ or $\alpha_p$ still have algebraic quotient stacks and algebraic classifying stacks.

## Expansion

Decompose into: (1) representability of the diagonal of $\mathcal{Y}$ from an fppf cover $\mathcal{X} \to \mathcal{Y}$ by an algebraic space; (2) construction of the stack of finite locally free degree-$d$ closed subspaces $\mathcal{H}_d(\mathcal{X}/\mathcal{Y})$ and proof that $\mathcal{H}_d$ is an algebraic stack via quotient presentations; (3) openness of the local complete intersection (lci) locus inside $\mathcal{H}_d(\mathcal{X}/\mathcal{Y})$; (4) proof that the lci locus maps smoothly and surjectively onto $\mathcal{Y}$ using flat-fiber slicing; and (5) specialization to the fppf groupoid quotient $[U/R]$.

## Depends on

- [Quotient stack of a smooth groupoid or smooth group scheme is algebraic](quotient-stack-of-a-smooth-groupoid-is-algebraic.md)
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Is Artin Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Quotient stack of a smooth groupoid or smooth group scheme is algebraic](quotient-stack-of-a-smooth-groupoid-is-algebraic.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Effective fpqc descent for affine morphisms](../flat-descent/effective-fpqc-descent-for-affine-morphisms.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Theorem ([Tag 06DC](https://stacks.math.columbia.edu/tag/06DC)) and Theorem ([Tag 06FI](https://stacks.math.columbia.edu/tag/06FI)).
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), Corollary 6.3, pp. 184–188.
