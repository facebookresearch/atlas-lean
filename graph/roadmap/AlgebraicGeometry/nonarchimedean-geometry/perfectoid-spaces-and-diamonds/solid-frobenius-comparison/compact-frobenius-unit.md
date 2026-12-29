# Frobenius linearization of the unit solid module

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\varphi(a)=a^p$ be the Frobenius endomorphism of $R=A^+/\pi$, let $\varphi^*$ be [Frobenius pullback](normalized-frobenius.md) on [solid $A^+/\pi$-modules](torsion-coefficients.md), and let $\varphi_*$ be restriction of scalars along $\varphi$. The **Frobenius linearization of the unit** is the isomorphism

$$
\ell:\varphi^*R=R\otimes_{R,\varphi}R\longrightarrow R,\qquad a\otimes b\longmapsto a^pb,
$$

in $\mathcal D_\square(A^+/\pi)$. Under the adjunction between $\varphi^*$ and $\varphi_*$ it corresponds to the $R$-linear map $R\to\varphi_*R$, $a\mapsto a^p$. It is the isomorphism by which the symmetric monoidal functor $\varphi^*$ preserves the unit.

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [Frobenius pullback on solid almost modules modulo a pseudouniformizer](normalized-frobenius.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Proposition 2.3.8(ii), p. 60 (base change is symmetric monoidal and left adjoint to restriction of scalars); Remark 2.12.16, p. 157 (linear and semilinear forms of a structure map); Definition 3.9.1(a), p. 244, and Lemma 3.9.9, p. 250 (the Frobenius of $A^+/\pi$). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
