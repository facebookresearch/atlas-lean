# Restriction of the section presheaf to an open Fσ subset

Let $X'\hookrightarrow X$ be an open $F_\sigma$ inclusion into a paracompact Hausdorff poset-stratified space, and use the induced $P$-stratification. For each $M\to S_X$ a left fibration, let $M'=S_{X'}\times_{S_X}M$. The restriction of $\Psi_X(M)$ along $\mathcal B(X')\hookrightarrow\mathcal B(X)$ is naturally isomorphic to $\Psi_{X'}(M')$ at the level of the section simplicial sets. The isomorphism is the pullback comparison on $U\subseteq X'$, where $f^{-1}U=U$.

## Depends on

- [The comparison of section presheaves under pullback](exit-section-presheaf-pullback.md)

## Proof

A closed subset of $X'$ is the intersection of $X'$ with a closed subset of $X$. Because $X'$ is $F_\sigma$ in $X$, this identifies $\mathcal B(X')$ with the open $F_\sigma$ subsets of $X$ contained in $X'$. For each such $U$, the map $\operatorname{Sing}_P(U)\to S_X$ has its specified factorization through $S_{X'}$. By the pullback universal property, maps $\operatorname{Sing}_P(U)\times\Delta^n\to M$ over $S_X$ are bijectively the maps to $M'$ over $S_{X'}$. These bijections are compatible with all simplicial operators and restrictions. No sheafification is involved in this identification.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Example A.9.8, for the exact pointwise isomorphism on open $F_\sigma$ subsets.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Proposition 7.1.1.1 and Remark 7.1.1.2, for the basis convention.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Proposition 2.1.4.10 for the strict pullback formula in slices. In this inclusion case the parameter maps factor through the supplied smaller base, and the pullback universal property gives the displayed isomorphism degreewise.
