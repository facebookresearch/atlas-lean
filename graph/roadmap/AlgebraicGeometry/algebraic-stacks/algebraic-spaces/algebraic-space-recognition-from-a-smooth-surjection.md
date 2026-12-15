# Algebraic-space recognition from a smooth surjection

Let $\mathrm{Sch}_{\alpha}$ denote the common underlying category of $\mathrm{Sch}_{\mathrm{fppf}}$ and $\mathrm{Sch}_{\mathrm{\acute{e}tale}}$, as in Topologies, Remark [Tag 03FF](https://stacks.math.columbia.edu/tag/03FF). Let $S$ be an object of $\mathrm{Sch}_{\alpha}$, and let $F : (\mathrm{Sch}_{\alpha}/S)^{\mathrm{opp}} \to \mathrm{Set}$ be a presheaf.

**Lemma.** Assume that:

1. $F$ is a sheaf for the étale topology;
2. the [diagonal](representable-diagonal-equivalences-for-sheaves.md) $\Delta : F \to F \times F$ is representable by [algebraic spaces](algebraic-space-fppf-sheaf-definition.md); and
3. there exist an object $U$ of $\mathrm{Sch}_{\alpha}/S$ and a surjective [smooth morphism](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) $U \to F$.

Then $F$ is an algebraic space.

## Expansion

- Prove the smooth-presentation bootstrap argument following Tag 076M.
- Prove the groupoid construction associated to the equivalence relation (Tag 043Y).
- Prove that its fppf quotient is an algebraic space (Tag 04S6).
- Prove that the smooth and étale topologies have the same sheaves (Tag 055V), and the identification of $F$ with the smooth quotient in the proof of Tag 07WF.
- Prove that the quotient map is surjective, flat, and locally of finite presentation (Tag 06PG).
- Prove the identification of the relation with the fibre product over the quotient (Tag 046O).
- Prove descent of smoothness and surjectivity (Tag 0429).
- Prove the isomorphism criterion for the resulting map of sheaves (Tag 00WN).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)

## Proof depends on

- Smooth-presentation bootstrap argument (Tag 076M).
- Groupoid associated to an equivalence relation (Tag 043Y).
- Algebraicity of the fppf quotient (Tag 04S6).
- Smooth and étale sheaves, and the smooth quotient identification in the proof of Tag 07WF (Tag 055V).
- Properties of the quotient map (Tag 06PG).
- Relation as a fibre product over the quotient (Tag 046O).
- Descent of smoothness and surjectivity (Tag 0429).
- Isomorphism criterion for sheaves (Tag 00WN).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Bootstrap, Lemma ([Tag 07WF](https://stacks.math.columbia.edu/tag/07WF)), and Topologies, Remark ([Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)).
