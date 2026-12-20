# Étale equivalence relation presentation of an algebraic space

Every surjective étale morphism $f \colon U \to F$ from a scheme $U$ to an algebraic space $F$ over $S$ determines an étale equivalence relation $j \colon R = U \times_F U \to U \times_S U$ whose coequalizer in the category of fppf sheaves is $F$.

Let $S$ be a scheme, let $F$ be an algebraic space over $S$, and let $f \colon U \to F$ be a surjective étale morphism from a scheme $U$ over $S$ to $F$. Set $R = U \times_F U$, which is a scheme by representability of the diagonal of $F$, and let $s, t \colon R \to U$ be the two projections and $j = (s, t) \colon R \to U \times_S U$.

**Lemma (Presentation of an algebraic space).**

1. The morphism $j = (s, t) \colon R \to U \times_S U$ defines an equivalence relation on the scheme $U$ over $S$ (it is a monomorphism and induces an equivalence relation on $T$-valued points for every $S$-scheme $T$).
2. Both projection morphisms $s, t \colon R \to U$ are étale (hence $j$ is an étale equivalence relation on $U$ over $S$).

Moreover, the diagram

$$R \underset{t}{\overset{s}{\rightrightarrows}} U \xrightarrow{\;f\;} F$$

is a coequalizer diagram in the category $\mathrm{Sh}((\mathrm{Sch}/S)_{\mathrm{fppf}})$ of fppf sheaves of sets, identifying $F$ with the quotient sheaf $U/R$.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)
- [Etale Equivalence Presentation](../fppf-stacks-atlases-and-small-sites/etale-space-presentations/etale-equivalence-presentation.md)
- [Quotient Sheaf](../fppf-stacks-atlases-and-small-sites/etale-space-presentations/quotient-sheaf.md)

## Proof depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)
- [Descent Hom Equiv](../fppf-stacks-atlases-and-small-sites/etale-space-presentations/descent-hom-equiv.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0262](https://stacks.math.columbia.edu/tag/0262)) and Definition ([Tag 02WS](https://stacks.math.columbia.edu/tag/02WS)).
- D. Knutson, [*Algebraic Spaces*](https://doi.org/10.1007/BFb0059750), Lecture Notes in Math. 203, Springer, 1971, Ch. II, §1.
