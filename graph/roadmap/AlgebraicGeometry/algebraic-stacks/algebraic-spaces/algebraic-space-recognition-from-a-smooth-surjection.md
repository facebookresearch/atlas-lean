# Algebraic-space recognition from a smooth surjection

Let $\mathrm{Sch}_{\alpha}$ denote the common underlying category of the big [fppf](../../grothendieck-topologies/fppf-topology-on-schemes.md) site $\mathrm{Sch}_{\mathrm{fppf}}$ and the big étale site $\mathrm{Sch}_{\mathrm{\acute{e}tale}}$. Let $S$ be an object of $\mathrm{Sch}_{\alpha}$, and let $F : (\mathrm{Sch}_{\alpha}/S)^{\mathrm{opp}} \to \mathrm{Set}$ be a presheaf.

Assume that:

1. $F$ is a sheaf for the étale topology;
2. the diagonal $\Delta : F \to F \times F$ is representable by [algebraic spaces](algebraic-space-fppf-sheaf-definition.md); and
3. there exist an object $U$ of $\mathrm{Sch}_{\alpha}/S$ and a surjective smooth morphism $U \to F$.

Then $F$ is an algebraic space.

## Expansion

- Define the big étale site and the common underlying category of the big fppf and étale sites (Topologies, Definition 021A and Remark 03FF).
- Define smoothness of a transformation from a scheme to a functor that is representable by algebraic spaces (Algebraic Stacks, Definition 03YK, with Morphisms of Spaces, Definition 03ZC).
- Define a transformation of functors representable by algebraic spaces (Algebraic Stacks, Definition 02ZW).
- Define surjective morphisms of algebraic spaces (Morphisms of Spaces, Definition 03ME).
- Define flat morphisms of algebraic spaces (Morphisms of Spaces, Definition 03ML).
- Define morphisms of algebraic spaces locally of finite presentation (Morphisms of Spaces, Definition 03XP).
- Define equivalence relations in algebraic spaces (Groupoids in Spaces, Definition 043C).
- Define groupoids in algebraic spaces (Groupoids in Spaces, Definition 043W).
- Define the quotient sheaf $U/R$ of a groupoid in algebraic spaces (Groupoids in Spaces, Definition 044J).
- Define smooth coverings of schemes (Topologies, Definition 021Z).
- Define étale coverings of schemes (Topologies, Definition 0215).
- Prove that an equivalence relation $j : R \to U \times_B U$ over an algebraic space $B$ extends uniquely to a groupoid in algebraic spaces $(U, R, s, t, c)$ over $B$ (Stacks, Tag 043Y).
- Prove that $U/R$ is an algebraic space for every groupoid in algebraic spaces $(U, R, s, t, c)$ over $S$ with $s$ and $t$ flat and locally of finite presentation and $j = (t, s) : R \to U \times_S U$ an equivalence relation (Stacks, Tag 04S6).
- Prove that every smooth covering of a scheme is refined by an étale covering (Stacks, Tag 055V).
- Prove that for every groupoid in algebraic spaces $(U, R, s, t, c)$ over $S$ with $s$ and $t$ flat and locally of finite presentation and $j = (t, s) : R \to U \times_S U$ an equivalence relation, the map $U \to U/R$ is surjective, flat and locally of finite presentation (Stacks, Tag 06PG).
- Prove that for an equivalence relation $j : R \to U \times_B U$ the map of sheaves $R \to U \times_{U/R} U$ is surjective (Stacks, Tag 046O).
- Prove that a morphism $f : X \to Y$ of algebraic spaces is smooth if its base change along each member of an fppf covering $\{Y_i \to Y\}$ is smooth (Stacks, Tag 0429).
- Prove that a map of sheaves on a site is an isomorphism if and only if it is injective and surjective (Stacks, Tag 00WN).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Bootstrap, Lemma ([Tag 07WF](https://stacks.math.columbia.edu/tag/07WF)), and Topologies, Remark ([Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)).
