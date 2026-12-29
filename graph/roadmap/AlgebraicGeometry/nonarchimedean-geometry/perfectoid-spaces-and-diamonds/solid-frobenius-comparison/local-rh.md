# The local Riemann–Hilbert functor modulo a pseudouniformizer

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$ that is strictly totally disconnected, meaning that every étale cover of $X$ splits, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\mathbb F_p(X)$ be the ring of continuous maps from the underlying topological space $|X|$ of $X$ to the discrete space $\mathbb F_p$, and write $R=\mathbb F_p(X)$ and $\mathcal D(R)$ for the derived $\infty$-category of $R$-modules. The **local Riemann–Hilbert functor**

$$
-\otimes_RA^{+a}/\pi:\mathcal D(R)\longrightarrow\mathcal D^a_\square(A^+/\pi)^\varphi
$$

is the colimit-preserving functor to [$\varphi$-modules](phi-enhancement.md) that sends $R$ to the [unit $\varphi$-module](almost-frobenius-unit.md) $A^{+a}/\pi$, with $R$ acting on it by [multiplication](fp-unit-functor.md). The [solid almost module](torsion-coefficients.md) underlying $K\otimes_RA^{+a}/\pi$ is the one attached to the base change $K\otimes_RA^+/\pi$ of $K$ along $R\to A^+/\pi$, regarded as a [discrete solid module](discrete-unit-induction.md), and its structure map is induced by that of the unit $\varphi$-module. The functor is symmetric monoidal. It is left adjoint to the functor of [Frobenius invariants](fp-unit-hom-functor.md):

$$
\operatorname{Hom}_\varphi(K\otimes_RA^{+a}/\pi,M)\simeq\operatorname{RHom}_R(K,M^\varphi)
$$

for all $K\in\mathcal D(R)$ and all $\varphi$-modules $M$ over $A^+/\pi$.

## Remarks

The source's claims beyond the statement above. For strictly totally disconnected $X$, the $\infty$-category $\mathcal D(R)$ is that of overconvergent étale $\mathbb F_p$-sheaves on $X$ (Mann, Lemma 3.9.18(iii), p. 254), and the local functors glue to a functor from overconvergent étale $\mathbb F_p$-sheaves to $\varphi$-modules on every untilted small v-stack with a pseudouniformizer dividing $p$ (Definition 3.9.21(a), pp. 255–256).

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- For a commutative ring $R$ acting on an object of a stable $\infty$-category with small colimits, the colimit-preserving functor on $\mathcal D(R)$ that sends $R$ to that object, and its right adjoint (statement prerequisite).

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [Discrete modules as solid modules over the plus ring modulo a pseudouniformizer](discrete-unit-induction.md)
- [Categories of $\varphi$-modules over the plus ring modulo a pseudouniformizer](phi-enhancement.md)
- [The unit $\varphi$-module over the plus ring modulo a pseudouniformizer](almost-frobenius-unit.md)
- [Action of continuous $\mathbb F_p$-valued functions on the unit $\varphi$-module](fp-unit-functor.md)
- [Frobenius invariants of a $\varphi$-module](fp-unit-hom-functor.md)
- [Is Etale](../perfectoid-untilting-sites/is-etale.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Lemma 2.12.20(i), p. 158 (underlying modules); Definition 2.12.23, pp. 159–160, and Proposition 3.9.8 with its proof, p. 249 (the functor and its right adjoint, in characteristic $p$); Definition 3.9.21, pp. 255–256 (untilts over $\mathbb Z_p$); Lemma 3.9.18(iii), p. 254. L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 7.15, p. 36 (strictly totally disconnected spaces). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
