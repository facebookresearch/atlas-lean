# Artin's representability theorem for fppf groupoids

Every stack in groupoids admitting a representable, surjective, flat, locally finitely presented morphism from an algebraic space is an algebraic stack; in particular, the quotient stack $[U/R]$ of any flat, locally finitely presented groupoid $(U, R, s, t, c)$ in algebraic spaces is an algebraic stack.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$.

**Theorem (Artin bootstrap theorem).**

1. Let $F \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of stacks in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. If $\mathcal{X}$ is representable by an algebraic space and $F$ is representable by algebraic spaces, surjective, flat, and locally of finite presentation, then $\mathcal{Y}$ is an algebraic stack over $S$ (it admits a surjective smooth morphism from a scheme).
2. (**Quotients of flat locally finitely presented groupoids**) Let $(U, R, s, t, c)$ be a groupoid in algebraic spaces over $S$ whose source and target morphisms $s, t \colon R \to U$ are flat and locally of finite presentation. Then the quotient stack $[U/R]$ is an algebraic stack over $S$.

This theorem is essential in positive characteristic, where finite flat non-smooth group schemes such as $\mu_p$ or $\alpha_p$ still have algebraic quotient stacks and algebraic classifying stacks.

## Depends on

- [Quotient stack of a smooth groupoid or smooth group scheme is algebraic](quotient-stack-of-a-smooth-groupoid-is-algebraic.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Quotient stack of a smooth groupoid or smooth group scheme is algebraic](quotient-stack-of-a-smooth-groupoid-is-algebraic.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Effective fpqc descent for affine morphisms](../flat-descent/effective-fpqc-descent-for-affine-morphisms.md)
- [An fppf cover by an algebraic space gives a representable diagonal](fppf-cover-by-an-algebraic-space-gives-a-representable-diagonal.md)
- [The finite Hilbert stack of an fppf cover by an algebraic space is algebraic](finite-hilbert-stack-of-an-fppf-cover-is-algebraic.md)
- [The lci locus is open in the finite Hilbert stack](lci-locus-is-open-in-the-finite-hilbert-stack.md)
- [The lci locus of the finite Hilbert stack is formally smooth on objects](lci-locus-of-the-finite-hilbert-stack-is-formally-smooth-on-objects.md)
- [The lci loci of the finite Hilbert stacks are surjective on objects](lci-loci-of-finite-hilbert-stacks-are-surjective-on-objects.md)
- [A flat locally finitely presented groupoid gives an fppf cover of its quotient stack](flat-groupoids-give-an-fppf-cover-of-the-quotient-stack.md)

## Expansion

- Prove that if $j : \mathcal X \to \mathcal Y$ is a 1-morphism of categories fibred in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ that is representable by algebraic spaces and $\mathcal Y$ is a stack in groupoids (respectively an algebraic stack), then so is $\mathcal X$ (Stacks Project, Lemma 94.15.5, Tag 05UN).
- Prove that $\mathcal H_d(\mathcal X/\mathcal Y) \to \mathcal Y$ is limit preserving on objects when $F$ is representable by algebraic spaces and locally of finite presentation (Stacks Project, Lemma 97.12.7, Tag 06CH).
- Prove that a 1-morphism representable by algebraic spaces is limit preserving on objects if and only if it is locally of finite presentation (Stacks Project, Lemma 97.5.3, Tag 06CX).
- Prove that a 1-morphism representable by algebraic spaces is formally smooth on objects if and only if it is formally smooth (Stacks Project, Lemma 97.6.3, Tag 06D3).
- Prove that a 1-morphism representable by algebraic spaces is surjective on objects if and only if it is surjective (Stacks Project, Lemma 97.7.3, Tag 06D7).
- Prove that the composition of two 1-morphisms that are limit preserving on objects is limit preserving on objects (Stacks Project, Lemma 97.5.2, Tag 06CW).
- Prove that the composition of two 1-morphisms that are formally smooth on objects is formally smooth on objects (Stacks Project, Lemma 97.6.2, Tag 06D2).
- Prove that the composition of two 1-morphisms that are surjective on objects is surjective on objects (Stacks Project, Lemma 97.7.2, Tag 06D6).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Theorem ([Tag 06DC](https://stacks.math.columbia.edu/tag/06DC)) and Theorem ([Tag 06FI](https://stacks.math.columbia.edu/tag/06FI)).
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), Corollary 6.3, pp. 184–188.
