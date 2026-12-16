# K-injective resolutions of module complexes

Let $R$ be an associative ring with identity. For every [cochain complex](../complexes-and-homology/cochain-complex.md) $A^\bullet$ of left $R$-modules, there exist a K-injective complex $I^\bullet$ of left $R$-modules and a quasi-isomorphism $i:A^\bullet\to I^\bullet$.

## Depends on

- [Cochain complexes](../complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Hom Cochain Complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)
- [Every cochain complex in a Grothendieck abelian category admits a quasi-isomorphism into a K-injective complex](../../../Algebra/not-yet-classified/functorial-resolution/exists-quasi-iso-is-kinjective-of-is-gro.md)
- [Is KInjective of injective of small bounded Above acyclic](../../../Algebra/not-yet-classified/criterion/is-kinjective-of-injective-of-small-boun.md)

## Expansion

- Define a complex $I$ in an abelian category $\mathcal A$ to be K-injective when the complex of abelian groups $\operatorname{Hom}^\bullet(X,I)$, with $\operatorname{Hom}^n(X,I)=\prod_p\operatorname{Hom}(X^p,I^{p+n})$, is acyclic for every acyclic complex $X$ (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a K-injective resolution of a complex $X$ as a quasi-isomorphism $X\to I$ with $I$ K-injective (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a complex $X$ in an abelian category to be acyclic when $H^n(X)=0$ for every $n$ (used without proof in Spaltenstein, 1988, Introduction).
- Define a morphism of complexes $f:X\to Y$ in an abelian category to be a quasi-isomorphism when the induced maps $H^n(X)\to H^n(Y)$ are isomorphisms for every $n$ (Spaltenstein, 1988, Introduction).
- Prove that every bounded-below cochain complex in an abelian category with enough injectives admits a quasi-isomorphism into a bounded-below cochain complex of injective objects (used without proof in Spaltenstein, 1988, 3.6(1)).
- Prove that every bounded-below cochain complex of injective objects in an abelian category is K-injective (used without proof in Spaltenstein, 1988, 3.6).
- Prove that the category of left $R$-modules is a Grothendieck abelian category (not covered in Spaltenstein, 1988).

## Sources

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica 65 (1988), 121–154, Introduction, Definition before Theorem C and Theorem C; Section 0, especially 0.11; Proposition 2.5; Section 3.6(1), Lemma 3.7, Section 3.10, Proposition 3.11.
