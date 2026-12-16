# K-injective resolutions of sheaf complexes

Let $X$ be a [topological space](../../../Topology/topological-spaces/topological-space.md) and let $\mathcal O$ be a sheaf of rings on $X$. For every [cochain complex](../complexes-and-homology/cochain-complex.md) $A^\bullet$ of sheaves of left $\mathcal O$-modules on $X$, there exist a K-injective complex $I^\bullet$ of sheaves of left $\mathcal O$-modules on $X$ and a quasi-isomorphism $i:A^\bullet\to I^\bullet$.

## Depends on

- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Hom Cochain Complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)
- [Every cochain complex in a Grothendieck abelian category admits a quasi-isomorphism into a K-injective complex](../../../Algebra/not-yet-classified/functorial-resolution/exists-quasi-iso-is-kinjective-of-is-gro.md)
- [Is KInjective of injective of small bounded Above acyclic](../../../Algebra/not-yet-classified/criterion/is-kinjective-of-injective-of-small-boun.md)

## Expansion

- Define a complex $I$ in an abelian category $\mathcal A$ to be K-injective when the complex of abelian groups $\operatorname{Hom}^\bullet(X,I)$, with $\operatorname{Hom}^n(X,I)=\prod_p\operatorname{Hom}(X^p,I^{p+n})$, is acyclic for every acyclic complex $X$ (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a K-injective resolution of a complex $X$ as a quasi-isomorphism $X\to I$ with $I$ K-injective (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a complex $X$ in an abelian category to be acyclic when $H^n(X)=0$ for every $n$ (used without proof in Spaltenstein, 1988, Introduction).
- Define a morphism of complexes $f:X\to Y$ in an abelian category to be a quasi-isomorphism when the induced maps $H^n(X)\to H^n(Y)$ are isomorphisms for every $n$ (Spaltenstein, 1988, Introduction).
- Prove that the category of sheaves of left $\mathcal O$-modules on $X$ is a Grothendieck abelian category (not covered in Spaltenstein, 1988).

## Sources

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica 65 (1988), 121–154, Introduction, Definition before Theorem C and Theorem D; Section 0, especially 0.11; Lemmas 4.3–4.4, Theorem 4.5.
