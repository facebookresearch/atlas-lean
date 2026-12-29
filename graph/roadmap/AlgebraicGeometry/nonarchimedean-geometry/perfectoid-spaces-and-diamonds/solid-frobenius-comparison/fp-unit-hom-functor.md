# Frobenius invariants of a $\varphi$-module

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$ that is strictly totally disconnected, meaning that every étale cover of $X$ splits, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\mathbb F_p(X)$ be the ring of continuous maps from the underlying topological space $|X|$ of $X$ to the discrete space $\mathbb F_p$. For a [$\varphi$-module](phi-enhancement.md) $M$ over $A^+/\pi$ with structure map $\alpha_M:\varphi^*M\to M$, the **Frobenius invariants** of $M$ are the complex of maps

$$
M^\varphi=\operatorname{Hom}_\varphi(A^{+a}/\pi,M)
$$

from the [unit $\varphi$-module](almost-frobenius-unit.md) to $M$, on which $\mathbb F_p(X)$ acts through its [action on the unit $\varphi$-module](fp-unit-functor.md). A map $M\to N$ of $\varphi$-modules induces $M^\varphi\to N^\varphi$ by composition, and this defines a functor

$$
(-)^\varphi:\mathcal D^a_\square(A^+/\pi)^\varphi\longrightarrow\mathcal D(\mathbb F_p(X))
$$

to the derived $\infty$-category of $\mathbb F_p(X)$-modules. Writing $u:\varphi^*(A^{+a}/\pi)\to A^{+a}/\pi$ for the structure map of the unit $\varphi$-module and $\operatorname{Hom}$ for complexes of maps of solid almost $A^+/\pi$-modules, one has

$$
M^\varphi=\operatorname{fib}\bigl(1-\Phi_M:\operatorname{Hom}(A^{+a}/\pi,M)\longrightarrow\operatorname{Hom}(A^{+a}/\pi,M)\bigr),\qquad\Phi_M(x)=\alpha_M\circ\varphi^*(x)\circ u^{-1}.
$$

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- For a commutative ring $R$ acting on an object of a stable $\infty$-category, the $R$-module structure on the complexes of maps out of that object (statement prerequisite).

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [Frobenius pullback on solid almost modules modulo a pseudouniformizer](normalized-frobenius.md)
- [Categories of $\varphi$-modules over the plus ring modulo a pseudouniformizer](phi-enhancement.md)
- [The unit $\varphi$-module over the plus ring modulo a pseudouniformizer](almost-frobenius-unit.md)
- [Action of continuous $\mathbb F_p$-valued functions on the unit $\varphi$-module](fp-unit-functor.md)
- [Is Etale](../perfectoid-untilting-sites/is-etale.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition 2.12.23(b) and (c), pp. 159–160 (invariants as an equalizer); proof of Proposition 3.9.8, p. 249 (the functor to $\mathcal D(\mathbb F_p(X))$, in characteristic $p$); Definition 3.9.21(b), p. 256 (untilts over $\mathbb Z_p$). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 7.15, p. 36 (strictly totally disconnected spaces). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
