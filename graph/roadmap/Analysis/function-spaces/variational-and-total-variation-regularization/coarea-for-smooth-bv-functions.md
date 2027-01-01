# Coarea identity for smooth functions of bounded variation

Let $d\ge 1$ and let $\Omega\subseteq\mathbb R^d$ be nonempty and open. Let $v\in C^\infty(\Omega)\cap\mathrm{BV}(\Omega)$ be real-valued. For $t\in\mathbb R$ put $E_t=\{x\in\Omega:v(x)>t\}$. Then

$$
\int_\Omega |\nabla v(x)|\,dx
=\int_{\mathbb R}\operatorname{Per}(E_t;\Omega)\,dt.
$$

The left side uses the Euclidean norm of the classical gradient, and the right side uses distributional perimeter relative to $\Omega$. Both integrals are Lebesgue integrals.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Distributional perimeter relative to an open set](relative-perimeter.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Layer-cake bound on distributional total variation](layer-cake-bound-for-total-variation.md)
- [Almost-everywhere differentiability of nondecreasing functions](../../real-functions/differential-calculus/almost-everywhere-differentiability/monotone-differentiable-almost-everywhere.md)
- [Weak gradients of minima and maxima](../sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-minima-and-maxima.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Eleonora Ficola, [*Existence and duality results for BV solutions to linear-growth variational problems with measure data*](https://ediss.sub.uni-hamburg.de/bitstream/ediss/12068/1/Dissertation_Ficola.pdf), doctoral dissertation, University of Hamburg, 2025, §2.3, Definition 2.31 and Theorem 2.38, pp. 28 and 30, with the whole open set as the Borel set and with smooth $v$.
- A. Chambolle, V. Caselles, M. Novaga, D. Cremers and T. Pock, [*An introduction to Total Variation for Image Analysis*](https://cvai.cit.tum.de/_media/spezial/bib/chambolle_et_al_10.pdf), lecture notes, hal-00437581, version 1, 30 November 2009, §1.2.1, first example after Definition 1.1, p. 12, for the smooth gradient integral, and §1.4, Theorem 3, (CA), p. 21.
- Ke Liang Xiao, [*An introduction to functions of bounded variation, sets of finite perimeter and some applications to geometric variational problems*](https://mcgill.scholaris.ca/server/api/core/bitstreams/12eb2db7-a327-45c8-91ce-90bb312e2c45/content), MSc thesis, McGill University, 2022, Appendix B, p. 85, the displays leading to and including (B.0.6), for the smooth case.
