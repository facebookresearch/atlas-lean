# The local Riemann–Hilbert functor is fully faithful

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$ that is strictly totally disconnected, meaning that every étale cover of $X$ splits, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\mathbb F_p(X)$ be the ring of continuous maps from the underlying topological space $|X|$ of $X$ to the discrete space $\mathbb F_p$, and write $R=\mathbb F_p(X)$. The [local Riemann–Hilbert functor](local-rh.md)

$$
-\otimes_RA^{+a}/\pi:\mathcal D(R)\longrightarrow\mathcal D^a_\square(A^+/\pi)^\varphi
$$

from the derived $\infty$-category of $R$-modules to [$\varphi$-modules](phi-enhancement.md) over $A^+/\pi$ is fully faithful: for all $K,L\in\mathcal D(R)$ the map of complexes

$$
\operatorname{RHom}_R(K,L)\longrightarrow\operatorname{Hom}_\varphi(K\otimes_RA^{+a}/\pi,\,L\otimes_RA^{+a}/\pi)
$$

is an isomorphism on cohomology in every degree. Equivalently, for every $L\in\mathcal D(R)$ the unit map $L\to(L\otimes_RA^{+a}/\pi)^\varphi$ to the [Frobenius invariants](fp-unit-hom-functor.md) is an isomorphism.

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- An isomorphism of $A^+/\pi$ with the quotient of the plus ring of the tilt of $X$ by a pseudouniformizer of the tilt, which reduces the statement to characteristic $p$ (proof prerequisite; Mann, proof of Lemma 3.1.6, p. 163).
- Commutation of Frobenius invariants with colimits and with restriction to a connected component of $X$ (proof prerequisite; Mann, Lemmas 3.9.5 and 3.9.7).
- Connected components of a strictly totally disconnected perfectoid space: each is $\operatorname{Spa}(C,C^+)$ with $C$ an algebraically closed perfectoid field (proof prerequisite; Scholze, Proposition 7.16, p. 36).
- In characteristic $p$, the equivalence between $\varphi$-modules over $A^+/\pi$ and $\pi$-complete $\varphi$-modules over $A^+$, and the comparison of Frobenius invariants over $A^+$ and over $A$ (proof prerequisite; Mann, Lemmas 3.9.2 and 3.9.4).

## Depends on

- [The local Riemann–Hilbert functor modulo a pseudouniformizer](local-rh.md)
- [Categories of $\varphi$-modules over the plus ring modulo a pseudouniformizer](phi-enhancement.md)
- [Frobenius invariants of a $\varphi$-module](fp-unit-hom-functor.md)
- [Is Etale](../perfectoid-untilting-sites/is-etale.md)

## Proof depends on

- [The roots of $X^p-X$ are the prime subfield](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/roots-of-x-p-minus-x.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Proposition 3.9.8, p. 249 (characteristic $p$); Theorem 3.9.23, p. 256, with Lemma 3.9.18(iii), p. 254, Proposition 3.2.14, p. 178, and Lemma 3.2.12, p. 176 (untilts over $\mathbb Z_p$). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 7.15 and Proposition 7.16, p. 36 (strictly totally disconnected spaces and their connected components). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
