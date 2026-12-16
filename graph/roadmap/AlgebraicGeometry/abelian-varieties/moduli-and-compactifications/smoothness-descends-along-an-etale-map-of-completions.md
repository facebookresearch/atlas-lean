# Smoothness descends along an étale map of completions

Here a Noetherian ring is *excellent* if it is universally catenary, the formal fibres of its local rings are geometrically regular, and every finitely generated algebra over it has an open regular locus (used without definition in Mumford, 1972, Introduction). Let $A$ be an excellent [Noetherian](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) [normal domain](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md), and let $I \subset A$ be an [ideal](../../../RingTheory/commutative-rings/ideal.md) with $\sqrt I = I$ such that $A$ is complete for the $I$-adic topology; put $S = \operatorname{Spec} A$ and $S_0 = \operatorname{Spec}(A/I)$. Let $X_1$ and $X_2$ be schemes locally of finite type over $S$, with $X_2$ proper over $S$, let $\pi \colon \mathfrak X_1 \to \mathfrak X_2$ be an [étale](../../schemes-and-morphisms/etale-morphism-of-schemes.md) surjective morphism of their $I$-adic completions, and let $B_1 \subset X_1$ and $B_2 \subset X_2$ be reduced closed subschemes with $I$-adic completions $\mathfrak B_1$ and $\mathfrak B_2$. If $X_1 \setminus B_1$ is [smooth](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) over $S$ of relative dimension $r$ and $\mathfrak B_1 \subset \pi^{-1}(\mathfrak B_2)$ as formal subschemes, then $X_2 \setminus B_2$ is smooth over $S$ of relative dimension $r$.

## Depends on

- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Normal domain](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md)
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideal.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)

## Proof depends on

None.

## Expansion

- Define a morphism $X \to S$ locally of finite type to be differentially smooth if its sheaf of differentials $\Omega_{X/S}$ is locally free and the canonical map from the symmetric algebra of $\Omega_{X/S}$ to the graded algebra $\bigoplus_n \mathcal I^n / \mathcal I^{n+1}$ of the ideal $\mathcal I$ of the diagonal of $X \times_S X$ is an isomorphism (used without definition in Mumford, 1972, proof of Proposition 4.1, citing A. Grothendieck, *Éléments de géométrie algébrique IV*, quatrième partie, 1967, Definition 16.10.1).
- Prove that a [flat](../../schemes-and-morphisms/flat-morphism-of-schemes.md) morphism locally of finite presentation that is differentially smooth of relative dimension $r$ is smooth of relative dimension $r$ (used without proof in Mumford, 1972, proof of Proposition 4.1, citing A. Grothendieck, *Éléments de géométrie algébrique IV*, quatrième partie, 1967, §16).

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: Proposition 4.1.
