# Characterizations of K-projective complexes

Let $\mathcal A$ be an abelian category, let $K(\mathcal A)$ be the homotopy category of [cochain complexes](../complexes-and-homology/cochain-complex.md) in $\mathcal A$, and let $D(\mathcal A)$ be the [derived category of $\mathcal A$](derived-category.md). Write $Q:K(\mathcal A)\to D(\mathcal A)$ for the localization [functor](../../categories-and-functors/functor.md). For every complex $A^\bullet$ in $\mathcal A$, the following conditions are equivalent.

1. $A^\bullet$ is K-projective.
2. For every complex $S^\bullet$ in $\mathcal A$, the natural homomorphism $\operatorname{Hom}_{K(\mathcal A)}(A^\bullet,S^\bullet)\to\operatorname{Hom}_{D(\mathcal A)}(Q(A^\bullet),Q(S^\bullet))$ is an isomorphism.
3. For all complexes $X^\bullet,Y^\bullet$ in $\mathcal A$ and every pair of morphisms $f:A^\bullet\to Y^\bullet$ and $s:X^\bullet\to Y^\bullet$ in $K(\mathcal A)$, with $s$ a quasi-isomorphism, there is a unique morphism $g:A^\bullet\to X^\bullet$ in $K(\mathcal A)$ such that $s\circ g=f$ in $K(\mathcal A)$.
4. For every complex $S^\bullet$ in $\mathcal A$ and every quasi-isomorphism $u:S^\bullet\to A^\bullet$ in $K(\mathcal A)$, there is a morphism $v:A^\bullet\to S^\bullet$ in $K(\mathcal A)$ such that $u\circ v=\operatorname{id}_{A^\bullet}$ in $K(\mathcal A)$.

## Depends on

- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [The derived category of an abelian category](derived-category.md)
- [Functor](../../categories-and-functors/functor.md)

## Proof depends on

- [The derived category of an abelian category](derived-category.md)
- [Hom Cochain Complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Expansion

- Define K-projective complex (Spaltenstein, Introduction, Definition before Theorem C).
- Define acyclic complex (used without definition in Spaltenstein, Introduction).
- Define quasi-isomorphism (Spaltenstein, Introduction).
- Define homotopy category of complexes (Spaltenstein, Introduction).
- Define abelian category (used without definition in Spaltenstein, Introduction).
- Define the localization functor from the homotopy category to the derived category (used without definition in Spaltenstein, Section 0.1).
- Prove that for cochain complexes $A^\bullet$ and $B^\bullet$ in an abelian category and every integer $n$, the $n$-th cohomology of the Hom complex $\operatorname{Hom}^\bullet(A^\bullet,B^\bullet)$ is the group of homotopy classes of chain maps $A^\bullet\to B^\bullet[n]$ (used without proof in Spaltenstein, 0.4(3)).

## Sources

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica 65 (1988), 121–154, Introduction, Definition before Theorem C; Section 0; Proposition 1.4.
