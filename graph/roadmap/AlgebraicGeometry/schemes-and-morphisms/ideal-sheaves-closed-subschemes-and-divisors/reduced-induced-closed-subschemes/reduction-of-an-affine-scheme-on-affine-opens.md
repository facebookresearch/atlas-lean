# The reduction of an affine scheme on its affine opens

Let $R$ be a commutative ring with identity, possibly the zero ring, and let $N=\sqrt{(0)}$ be its nilradical. Put $X=\operatorname{Spec}R$ and $X'=\operatorname{Spec}(R/N)$, with structure sheaves $\mathcal O_X$ and $\mathcal O_{X'}$. Let $i:X'\to X$ be the morphism of schemes induced by the quotient map $R\to R/N$. The scheme $X'$, with this morphism, is called the reduction of $X$.

For every affine open $U\subseteq X$, the inverse image $i^{-1}(U)$ is an affine open of $X'$, and the ring homomorphism $\mathcal O_X(U)\to\mathcal O_{X'}(i^{-1}(U))$ given by $i$ is surjective, with kernel the nilradical of $\mathcal O_X(U)$. In other words, $i$ identifies $\mathcal O_{X'}(i^{-1}(U))$ with the quotient of $\mathcal O_X(U)$ by its nilradical.

## Depends on

- [Nilradical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Morphisms between affine schemes](../../schemes-affine-schemes-and-stalks/morphisms-between-affine-schemes/statement.md) — the morphism of spectra induced by a ring homomorphism.
- [Schemes and their affine charts](../../schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md) — affine opens.
- [A ringed space](../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/ringed-space.md) — section rings.

## Proof depends on

- [A surjective ring homomorphism induces a closed immersion of spectra](../../immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersions-from-surjective-ring-homomorphisms.md) — the closed immersion $i$.
- [Testing a closed immersion on affine opens](../../immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersions-on-affine-opens.md) — inverse images and sections of a closed immersion over affine opens.
- [Radical ideals are exactly those with reduced quotient](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/radical-ideals-are-exactly-those-with-reduced-qu/radical-ideals-are-exactly-those-with-reduced-qu.md) — $R/N$ is reduced.
- [The spectrum of a ring is reduced exactly when the ring is](../../schemes-affine-schemes-and-stalks/reduced-schemes/reduced-affine-schemes.md) — $X'$ is reduced.
- [Recovering prime ideals by contraction](../../../../RingTheory/integral-extensions/a-power-criterion-for-a-homeomorphism-of-spectra/recovering-prime-ideals-by-contraction.md) — $i$ is a homeomorphism.
- [Ker eq vanishing Ideal of is Reduced](ker-eq-vanishing-ideal-of-is-reduced.md) — the kernel of a morphism from a reduced scheme.
- [Global sections of the spectrum of a ring](../../schemes-affine-schemes-and-stalks/morphisms-between-affine-schemes/global-sections-of-the-spectrum-of-a-ring.md) — $\mathcal O_X(U)\cong A$ for an affine open $U\cong\operatorname{Spec}A$.
- [The nilradical of a commutative ring is the intersection of its prime ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md) — the elements that lie in every prime ideal.

## Sources

- The Stacks Project, Lemma 26.12.4 and its proof, <https://stacks.math.columbia.edu/tag/01J3>, for the closed subset $T=X$ of $X=\operatorname{Spec}R$: on an affine open $\operatorname{Spec}A$, the reduced closed subscheme supported on $T$ is $\operatorname{Spec}(A/I)$, with $I$ the radical ideal whose zero set is all of $\operatorname{Spec}A$. Definition 26.12.5, <https://stacks.math.columbia.edu/tag/01J4>, for the name reduction.
