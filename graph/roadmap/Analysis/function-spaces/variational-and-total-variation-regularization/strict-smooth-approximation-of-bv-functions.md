# Strict approximation of $\mathrm{BV}$ functions by smooth functions

Let $d\ge 1$, let $\Omega\subseteq\mathbb R^d$ be nonempty and open, and let $u\in\mathrm{BV}(\Omega)$ be real-valued. There is a sequence $(u_k)_{k\ge 1}$ in $C^\infty(\Omega)\cap\mathrm{BV}(\Omega)$ such that

$$
\|u_k-u\|_{L^1(\Omega)}\longrightarrow 0,
\qquad
\operatorname{TV}(u_k;\Omega)=\int_\Omega |\nabla u_k(x)|\,dx
\longrightarrow\operatorname{TV}(u;\Omega).
$$

Here $\operatorname{TV}$ denotes distributional total variation, and $|\nabla u_k|$ is the Euclidean norm of the classical gradient.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Lower semicontinuity and compact embedding of $\mathrm{BV}(\Omega)$](bv-lower-semicontinuity-and-compactness.md): the lower semicontinuity assertion only.
- [Existence of smooth partitions of unity](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Standard Friedrichs mollifier on Euclidean space](../sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Mollification](../sobolev-spaces-and-variational-foundations/mollification.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- Connor Mooney, [*Minimal Surfaces*](https://webapps.math.uci.edu/~mooneycr/MinimalSurfaces_Notes.pdf), lecture notes, PDF dated 19 August 2015, §2.3, Theorem 1 and proof sketch, p. 6.
- A. Chambolle, V. Caselles, M. Novaga, D. Cremers and T. Pock, [*An introduction to Total Variation for Image Analysis*](https://cvai.cit.tum.de/_media/spezial/bib/chambolle_et_al_10.pdf), lecture notes, hal-00437581, version 1, 30 November 2009, §1.2.4, Theorem 1(i)–(ii), p. 16.
- Eleonora Ficola, [*Existence and duality results for BV solutions to linear-growth variational problems with measure data*](https://ediss.sub.uni-hamburg.de/bitstream/ediss/12068/1/Dissertation_Ficola.pdf), doctoral dissertation, University of Hamburg, 2025, §2.2, Definitions 2.16 and 2.19, pp. 21–22, and §2.11, Theorem 2.103, p. 56.
