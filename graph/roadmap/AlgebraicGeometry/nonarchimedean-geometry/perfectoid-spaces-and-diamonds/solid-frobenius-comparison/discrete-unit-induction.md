# Discrete modules as solid modules over the plus ring modulo a pseudouniformizer

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$. Let $R=A^+/\pi$, a discrete ring, and let $\mathcal D(R)$ be the derived $\infty$-category of $R$-modules. **Discrete induction** is the functor

$$
\delta:\mathcal D(R)\longrightarrow\mathcal D_\square(A^+/\pi)
$$

that regards a complex of $R$-modules as a complex of discrete condensed $R$-modules, which is a [solid $A^+/\pi$-module](torsion-coefficients.md). It preserves colimits and is $R$-linear, and it sends $R$ to the unit $R$ of $\mathcal D_\square(A^+/\pi)$; these properties determine it. It is fully faithful and symmetric monoidal. Its right adjoint sends a solid module $N$ to its value on the one-point set, $N(*)=\operatorname{RHom}_{\mathcal D_\square(A^+/\pi)}(R,N)$, so that

$$
\operatorname{RHom}_{\mathcal D_\square(A^+/\pi)}(\delta K,N)\simeq\operatorname{RHom}_R(K,N(*))
$$

for all $K\in\mathcal D(R)$ and $N\in\mathcal D_\square(A^+/\pi)$.

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [Discrete condensed objects: definition](../../../../CategoryTheory/condensed-mathematics/discrete-condensed-objects/statement.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition 2.1.1(b) and (c), p. 31, and Remark 2.2.9, p. 41 (discrete objects; their inclusion is fully faithful, with right adjoint the restriction to finite sets, that is, the value on the one-point set); Section 2.10, the paragraph before Remark 2.10.1, p. 138, with Definition 2.9.11, p. 125, for the scheme $\operatorname{Spec}R$ and the cardinal $\omega$ (the discrete objects of $\mathcal D_\square(A^+/\pi)$ form a full subcategory closed under small colimits and tensor products, which is the derived $\infty$-category of $R$-modules). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
