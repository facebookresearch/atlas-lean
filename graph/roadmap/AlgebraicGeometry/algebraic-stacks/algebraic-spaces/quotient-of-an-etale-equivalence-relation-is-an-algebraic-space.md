# Quotient of an étale equivalence relation is an algebraic space

For any étale equivalence relation $j = (s, t) \colon R \to U \times_S U$ on a scheme $U$ over $S$, the fppf quotient sheaf $U/R$ is an algebraic space over $S$, and the quotient map $U \to U/R$ is surjective and étale.

Let $S$ be a scheme, let $U$ be a scheme over $S$, and let $j = (s, t) \colon R \to U \times_S U$ be an étale equivalence relation on $U$ over $S$: $s, t \colon R \to U$ are étale morphisms of schemes, $j$ is a monomorphism, and for every $S$-scheme $T$ the image of $R(T) \to U(T) \times U(T)$ is an equivalence relation. Let $U/R$ denote the coequalizer of $s, t \colon h_R \rightrightarrows h_U$ in $\mathrm{Sh}((\mathrm{Sch}/S)_{\mathrm{fppf}})$.

**Theorem (Quotient presentation theorem).**

1. The fppf quotient sheaf $U/R$ is an algebraic space over $S$.
2. The canonical morphism $q \colon U \to U/R$ is representable, surjective, and étale, and the canonical morphism $R \to U \times_{U/R} U$ is an isomorphism.

Equivalently, $(U, R, q)$ is an étale presentation of $U/R$. In the proof, for any scheme $T$ and $T \to U/R$, passing to an fppf cover of $T$ that lifts to $U$ expresses $T \times_{U/R} U \to T$ via a descent datum of Zariski-locally quasi-affine morphisms over $T$, which is effective by fpqc descent for quasi-affine morphisms and Zariski gluing, establishing representability of $q$ and of the diagonal of $U/R$.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Etale Equivalence Presentation](../fppf-stacks-atlases-and-small-sites/etale-space-presentations/etale-equivalence-presentation.md)
- [Quotient Sheaf](../fppf-stacks-atlases-and-small-sites/etale-space-presentations/quotient-sheaf.md)
- [Effective fpqc descent for quasi-affine morphisms](../flat-descent/effective-fpqc-descent-for-quasi-affine-morphisms.md)

## Proof depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)
- [Effective fpqc descent for quasi-affine morphisms](../flat-descent/effective-fpqc-descent-for-quasi-affine-morphisms.md)
- [Descent Hom Equiv](../fppf-stacks-atlases-and-small-sites/etale-space-presentations/descent-hom-equiv.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Theorem ([Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)).
- D. Knutson, [*Algebraic Spaces*](https://doi.org/10.1007/BFb0059750), Lecture Notes in Math. 203, Springer, 1971, Ch. II, Proposition 1.3 and §1.
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Theorem 5.2.5.
