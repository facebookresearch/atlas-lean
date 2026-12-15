# Algebraic-space recognition from a smooth surjection

Let $\mathrm{Sch}_{\alpha}$ denote the common underlying category of the big [fppf](../../grothendieck-topologies/fppf-topology-on-schemes.md) site $\mathrm{Sch}_{\mathrm{fppf}}$ and the big étale site $\mathrm{Sch}_{\mathrm{\acute{e}tale}}$. Let $S$ be an object of $\mathrm{Sch}_{\alpha}$, and let $F : (\mathrm{Sch}_{\alpha}/S)^{\mathrm{opp}} \to \mathrm{Set}$ be a presheaf.

**Lemma.** Assume that:

1. $F$ is a sheaf for the étale topology;
2. the [diagonal](representable-diagonal-equivalences-for-sheaves.md) $\Delta : F \to F \times F$ is representable by [algebraic spaces](algebraic-space-fppf-sheaf-definition.md); and
3. there exist an object $U$ of $\mathrm{Sch}_{\alpha}/S$ and a surjective smooth morphism $U \to F$.

Then $F$ is an algebraic space.

## Expansion

- Define the big étale site and the common underlying category of the big fppf and étale sites (Topologies, Definition 021A and Remark 03FF).
- Define smoothness of a transformation from a scheme to a functor that is representable by algebraic spaces (Algebraic Stacks, Definition 03YK, with Morphisms of Spaces, Definition 03ZC).
- Prove the smooth-presentation bootstrap argument following Tag 076M.
- Prove the groupoid construction associated to the equivalence relation (Tag 043Y).
- Prove that its fppf quotient is an algebraic space (Tag 04S6).
- Prove that the smooth and étale topologies have the same sheaves (Tag 055V).
- Prove that the quotient map is surjective, flat, and locally of finite presentation (Tag 06PG).
- Prove the identification of the relation with the fibre product over the quotient (Tag 046O).
- Prove descent of smoothness and surjectivity (Tag 0429).
- Prove the isomorphism criterion for the resulting map of sheaves (Tag 00WN).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Bootstrap, Lemma ([Tag 07WF](https://stacks.math.columbia.edu/tag/07WF)), and Topologies, Remark ([Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)).
