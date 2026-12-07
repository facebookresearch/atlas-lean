# The Baumslag–Solitar group BS(2, 3) is not Hopfian

The endomorphism of $BS(2,3)=\langle a,b\mid ba^2b^{-1}=a^3\rangle$ given by $a\mapsto a^2$, $b\mapsto b$ is surjective but not injective. Hence $BS(2,3)$, a two-generator one-relator group, is not Hopfian: it is isomorphic to one of its proper quotients.

**Proof sketch.** The map is well defined because $b\,a^4\,b^{-1}=a^6$ follows from the relation, and surjective because $a=a^3a^{-2}=(ba^2b^{-1})a^{-2}$ lies in its image. Non-injectivity needs more advanced tools such as Britton's lemma.

## Depends on

- [Baumslag–Solitar groups](baumslag-solitar-group.md)
- [Finitely generated group](finitely-generated-group.md), for the two-generator group
- [Hopfian groups](../../../varieties-and-equations/varieties-of-groups/hopfian-quotients-of-free-groups/is-hopfian.md), for Hopfian
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md), for proper quotients

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](universal-property-of-presented-groups.md)
- [Britton's lemma](../../../free-groups/free-products/brittons-lemma.md)

Further prerequisites to separate are described under Expansion.

## Expansion

Separate an explicit element of the kernel, for example the commutator $[a,\,bab^{-1}]$, whose image $[a^2,\,ba^2b^{-1}]=[a^2,a^3]$ is trivial, and the proof that this element is nontrivial in $BS(2,3)$ by Britton's lemma applied to the HNN extension of $\langle a\rangle$.

## Background

- [Finitely generated free groups are Hopfian](../../../free-groups/residual-properties-of-free-groups/finitely-generated-free-groups-hopfian.md): finitely generated free groups, by contrast, are Hopfian.
- [Malcev's theorem: finitely generated residually finite groups are Hopfian](../residually-finite-groups-hopfian.md): so $BS(2,3)$ is not residually finite.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Example 1.2.22 (statement; the proof is referred to Baumslag and Solitar, *Some two-generator one-relator non-Hopfian groups*, Bull. Amer. Math. Soc. 68 (1962), 199–201).
