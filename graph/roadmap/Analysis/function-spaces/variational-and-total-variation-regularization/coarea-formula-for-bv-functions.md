# Fleming–Rishel coarea formula for $\mathrm{BV}(\Omega)$ functions

Let $d\ge 1$ and let $\Omega\subseteq\mathbb R^d$ be nonempty and open. For a real $u\in L^1(\Omega)$ write $E_t=\{x\in\Omega:u(x)>t\}$ for $t\in\mathbb R$. Write $\operatorname{TV}$ for distributional total variation and $\operatorname{Per}(E;\Omega)$ for the perimeter of a measurable set $E$ tested against vector fields compactly supported in $\Omega$.

If $u\in\mathrm{BV}(\Omega)$, the map $t\mapsto\operatorname{Per}(E_t;\Omega)$ is Lebesgue measurable, $E_t$ has finite perimeter in $\Omega$ for Lebesgue-almost every $t\in\mathbb R$, and

$$
\operatorname{TV}(u;\Omega)=\int_{-\infty}^{\infty}\operatorname{Per}(E_t;\Omega)\,dt.
$$

Conversely, if the integral is finite, then $u\in\mathrm{BV}(\Omega)$ and the equality holds.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Distributional perimeter relative to an open set](relative-perimeter.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Layer-cake bound on distributional total variation](layer-cake-bound-for-total-variation.md)
- [Strict approximation of $\mathrm{BV}$ functions by smooth functions](strict-smooth-approximation-of-bv-functions.md)
- [Coarea identity for smooth functions of bounded variation](coarea-for-smooth-bv-functions.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Lower semicontinuity of relative perimeter](lower-semicontinuity-of-relative-perimeter.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- Eleonora Ficola, [*Existence and duality results for BV solutions to linear-growth variational problems with measure data*](https://ediss.sub.uni-hamburg.de/bitstream/ediss/12068/1/Dissertation_Ficola.pdf), doctoral dissertation, University of Hamburg, 2025, §2.3, Definition 2.31 and Theorem 2.38, pp. 28 and 30, taking the Borel set to be the whole open set.
- A. Chambolle, V. Caselles, M. Novaga, D. Cremers and T. Pock, [*An introduction to Total Variation for Image Analysis*](https://cvai.cit.tum.de/_media/spezial/bib/chambolle_et_al_10.pdf), lecture notes, hal-00437581, version 1, 30 November 2009, §1.4, Theorem 3, (CA), pp. 21–22.
- Ke Liang Xiao, [*An introduction to functions of bounded variation, sets of finite perimeter and some applications to geometric variational problems*](https://mcgill.scholaris.ca/server/api/core/bitstreams/12eb2db7-a327-45c8-91ce-90bb312e2c45/content), MSc thesis, McGill University, 2022, Appendix B, (B.0.2)–(B.0.3) and the following sentence, pp. 82–83, for the converse.
- L. C. Evans and R. F. Gariepy, [*Measure Theory and Fine Properties of Functions*](https://doi.org/10.1201/b18333), rev. ed., CRC Press, 2015: Section 5.5 (not read; unverified).
- L. Ambrosio, N. Fusco, and D. Pallara, [*Functions of Bounded Variation and Free Discontinuity Problems*](https://global.oup.com/academic/product/functions-of-bounded-variation-and-free-discontinuity-problems-9780198502456), Oxford University Press, 2000: Section 3.4 (not read; unverified).
