# Every perfect $\varphi$-module is in the image of the local Riemann–Hilbert functor

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$ that is strictly totally disconnected, meaning that every étale cover of $X$ splits, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\mathbb F_p(X)$ be the ring of continuous maps from the underlying topological space $|X|$ of $X$ to the discrete space $\mathbb F_p$, and write $R=\mathbb F_p(X)$. Let $M$ be a [$\varphi$-module](phi-enhancement.md) over $A^+/\pi$ that is [perfect](local-rhperfect.md), that is, whose underlying solid almost module is weakly almost perfect. Then there are a perfect complex $K$ of $R$-modules and an isomorphism of $\varphi$-modules

$$
K\otimes_RA^{+a}/\pi\simeq M
$$

from its image under the [local Riemann–Hilbert functor](local-rh.md).

## Remarks

The source's claims beyond the statement above. One can take for $K$ the [Frobenius invariants](fp-unit-hom-functor.md) $M^\varphi$, with the isomorphism given by the counit $M^\varphi\otimes_RA^{+a}/\pi\to M$ (Mann, proof of Proposition 3.9.8, pp. 249–250). Together with [full faithfulness](local-rhfully-faithful.md) and [preservation of perfect objects](local-rhperfect.md), the local Riemann–Hilbert functor restricts to a symmetric monoidal equivalence between perfect complexes of $R$-modules and perfect $\varphi$-modules over $A^+/\pi$ (Mann, Theorem 3.9.23, p. 256).

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- Dualizable objects of $\mathcal D^a_\square(A^+/\pi)$ and of its $\varphi$-modules, and their identification with the weakly almost perfect ones (proof prerequisite; Mann, Proposition 3.7.5 and Lemma 3.9.16(ii)).
- Reduction to characteristic $p$ and to a connected component of $X$: the inputs used for [full faithfulness](local-rhfully-faithful.md), and detection of isomorphisms of solid almost $A^+/\pi$-modules after base change to the connected components of $\operatorname{Spec}A^+/\pi$, which correspond to those of $X$ (proof prerequisite; Mann, Lemma 2.10.12, p. 142, and Lemma 3.9.7, p. 248).
- In characteristic $p$, boundedness of dualizable $\pi$-complete $\varphi$-modules over $A^+$ and their dualizability for the solid tensor product, the comparison of Frobenius invariants over $A^+$ and over $A$, and detection of isomorphisms between almost compact $\varphi$-modules after base change to $A$ (proof prerequisite; Mann, Lemmas 3.9.2, 3.9.3, 3.9.4 and 3.9.6).
- Identification of the dualizable solid modules over $(C,C^+)$, for $C$ an algebraically closed perfectoid field of characteristic $p$, with the perfect complexes of $C$-modules (proof prerequisite; Mann, p. 250, who cites Andreychev, arXiv:2105.12591, Theorems 5.9 and 5.50).
- Existence of a basis of Frobenius-fixed vectors for every $\varphi$-module structure on a finite-dimensional vector space over an algebraically closed field of characteristic $p$ (proof prerequisite; Mann, proof of Proposition 3.9.8, p. 250, who cites SGA 7, Exposé XXII, Proposition 1.1 (not read; unverified)).

## Depends on

- [Categories of $\varphi$-modules over the plus ring modulo a pseudouniformizer](phi-enhancement.md)
- [The local Riemann–Hilbert functor modulo a pseudouniformizer](local-rh.md)
- [The local Riemann–Hilbert functor preserves perfect objects](local-rhperfect.md)
- [Is Etale](../perfectoid-untilting-sites/is-etale.md)

## Proof depends on

- [Frobenius invariants of a $\varphi$-module](fp-unit-hom-functor.md)
- [The local Riemann–Hilbert functor is fully faithful](local-rhfully-faithful.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Proposition 3.9.8 with its proof, pp. 249–250, and Proposition 3.7.5, p. 231 (the statement in characteristic $p$); Lemma 3.9.16(ii), p. 254; Lemma 3.9.20, p. 255; Theorem 3.9.23, p. 256, with Lemma 3.9.18(iii), p. 254, Proposition 3.2.14, p. 178, and Lemma 3.2.12, p. 176 (untilts over $\mathbb Z_p$). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 7.15, p. 36 (strictly totally disconnected spaces). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
