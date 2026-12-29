# Categories of $\varphi$-modules over the plus ring modulo a pseudouniformizer

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\varphi^*$ be [Frobenius pullback](normalized-frobenius.md) on the $\infty$-category $\mathcal D^a_\square(A^+/\pi)$ of [solid almost $A^+/\pi$-modules](torsion-coefficients.md). A **$\varphi$-module** over $A^+/\pi$ is an object $M$ of $\mathcal D^a_\square(A^+/\pi)$ together with an isomorphism $\alpha_M:\varphi^*M\to M$. The $\varphi$-modules form the symmetric monoidal $\infty$-category

$$
\mathcal D^a_\square(A^+/\pi)^\varphi=\operatorname{eq}\bigl(\mathrm{id},\varphi^*:\mathcal D^a_\square(A^+/\pi)\rightrightarrows\mathcal D^a_\square(A^+/\pi)\bigr),
$$

the equalizer of the identity and $\varphi^*$ in symmetric monoidal $\infty$-categories. It is stable and, since $\varphi$ is the identity on $\mathbb F_p$, linear over $\mathbb F_p$. The complex of maps between two $\varphi$-modules $M$ and $N$, a complex of $\mathbb F_p$-modules, is the fibre

$$
\operatorname{Hom}_\varphi(M,N)=\operatorname{fib}\bigl(\operatorname{Hom}(M,N)\longrightarrow\operatorname{Hom}(\varphi^*M,N),\quad f\longmapsto f\circ\alpha_M-\alpha_N\circ\varphi^*f\bigr),
$$

where $\operatorname{Hom}$ denotes complexes of maps in $\mathcal D^a_\square(A^+/\pi)$. Composition makes $\operatorname{Hom}_\varphi(M,M)$ an associative algebra in the derived $\infty$-category of $\mathbb F_p$-modules. The forgetful functor $(M,\alpha_M)\mapsto M$ is symmetric monoidal and conservative and preserves small colimits.

## Expansion

This page becomes ready once these remaining prerequisites are stated:

- Equalizers of two functors between $\mathbb F_p$-linear symmetric monoidal stable $\infty$-categories, with their complexes of maps and the associative algebra of endomorphisms of an object (statement prerequisite).

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [Frobenius pullback on solid almost modules modulo a pseudouniformizer](normalized-frobenius.md)
- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [Categorical Limit](../../../../CategoryTheory/not-yet-classified/categorical-coefficient-limits/categorical-limit.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition 2.12.15(b) and Remark 2.12.16, pp. 156–157, and Lemma 2.12.18(i) and (ii), p. 157 (modules with a semilinear structure map and their forgetful functor); Definition 2.12.23(c) and Remark 2.12.25, p. 160 (linearity over $\mathbb F_p$); Definition 3.9.1, p. 244, and Definition 3.9.10(b), p. 251 ($\varphi$-modules). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- T. Nikolaus and P. Scholze, "On topological cyclic homology", *Acta Mathematica* 221 (2018), no. 2, 203–409, <https://doi.org/10.4310/ACTA.2018.v221.n2.a1>; read as arXiv:1707.01799v2, <https://arxiv.org/abs/1707.01799v2>: Definition II.1.4 and Proposition II.1.5(ii) (maps in a lax equalizer, of which the equalizer is a full subcategory).
