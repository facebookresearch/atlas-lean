# Frobenius pullback on solid almost modules modulo a pseudouniformizer

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Then $R=A^+/\pi$ is an $\mathbb F_p$-algebra; let $\varphi:R\to R$, $a\mapsto a^p$, be its Frobenius endomorphism.

**Frobenius pullback** $\varphi^*M=M\otimes_{R,\varphi}R$ is base change along $\varphi$ on the $\infty$-categories of [solid and of solid almost $A^+/\pi$-modules](torsion-coefficients.md):

$$
\varphi^*:\mathcal D_\square(A^+/\pi)\longrightarrow\mathcal D_\square(A^+/\pi),\qquad
\varphi^*:\mathcal D^a_\square(A^+/\pi)\longrightarrow\mathcal D^a_\square(A^+/\pi).
$$

On solid modules $\varphi^*$ is the left adjoint of restriction of scalars $\varphi_*$ along $\varphi$, and it sends $R_\square[S]$ to $R_\square[S]$ for every extremally disconnected profinite set $S$. It preserves almost isomorphisms, and the functor on solid almost modules is the one it induces, so $\varphi^*(M^a)\simeq(\varphi^*M)^a$ for every solid module $M$. Both functors are symmetric monoidal and preserve colimits.

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- Base change of solid modules along a homomorphism of discrete rings, as a symmetric monoidal functor left adjoint to restriction of scalars (statement prerequisite).
- Preservation of almost isomorphisms by base change along the Frobenius endomorphism of $A^+/\pi$ (statement prerequisite).

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [The Frobenius power endomorphism](../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Proposition 2.3.2, p. 57, and Proposition 2.3.8(ii), p. 60 (base change of complete modules); Definition 3.9.1(a), p. 244, and Lemma 3.9.9, p. 250 (Frobenius pullback). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
