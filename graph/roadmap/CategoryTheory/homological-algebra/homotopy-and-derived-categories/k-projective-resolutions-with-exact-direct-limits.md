# K-projective resolutions in abelian categories with exact direct limits and enough projectives

Let $\mathcal A$ be an abelian category in which direct limits exist and are exact and which has enough projectives. For every [cochain complex](../complexes-and-homology/cochain-complex.md) $A^\bullet$ in $\mathcal A$, there exist a K-projective complex $P^\bullet$ in $\mathcal A$ and a quasi-isomorphism $p:P^\bullet\to A^\bullet$.

## Depends on

- [Cochain complexes](../complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Hom Cochain Complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Expansion

- Define a complex $P$ in an abelian category $\mathcal A$ to be K-projective when the complex of abelian groups $\operatorname{Hom}^\bullet(P,X)$, with $\operatorname{Hom}^n(P,X)=\prod_p\operatorname{Hom}(P^p,X^{p+n})$, is acyclic for every acyclic complex $X$ (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a K-projective resolution of a complex $X$ as a quasi-isomorphism $P\to X$ with $P$ K-projective (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a complex $X$ in an abelian category to be acyclic when $H^n(X)=0$ for every $n$ (used without definition in Spaltenstein, 1988, Introduction).
- Define a morphism of complexes $f:X\to Y$ in an abelian category to be a quasi-isomorphism when the induced maps $H^n(X)\to H^n(Y)$ are isomorphisms for every $n$ (Spaltenstein, 1988, Introduction).
- Prove that every bounded-above cochain complex in an abelian category with enough projectives admits a quasi-isomorphism from a bounded-above cochain complex of projective objects (used without proof in Spaltenstein, 1988, Example 3.2(a)).
- Prove that every bounded-above cochain complex of projective objects in an abelian category with enough projectives is K-projective (used without proof in Spaltenstein, 1988, Example 3.2(a)).
- Define an abelian category as an additive category with kernels and cokernels in which every monomorphism is the kernel of a morphism and every epimorphism is the cokernel of a morphism (used without definition in Spaltenstein, 1988, Introduction).

## Sources

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica 65 (1988), 121–154, Introduction, Definition before Theorem C; Section 0; Section 3.1(1), Example 3.2(a), Lemma 3.3, Theorem 3.4, Corollary 3.5.
