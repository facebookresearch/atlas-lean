# The absolutely continuous spectrum from the essential closure of finite positive boundary values

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and let $F(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$ for $\operatorname{Im}z>0$. Write $m$ for Lebesgue measure and $\mu_{\rm ac}$ for the absolutely continuous part of $\mu$ relative to $m$. Let

$$M_{\rm ac}=\left\{x\in\mathbb R:0<\limsup_{y\downarrow0}\operatorname{Im}F(x+iy)<+\infty\right\}.$$

The closed support $\sigma(\mu_{\rm ac})$ is the **essential closure** of $M_{\rm ac}$ with respect to $m$. Explicitly, $x\in\sigma(\mu_{\rm ac})$ if and only if for every $r>0$,

$$m\bigl((x-r,x+r)\cap M_{\rm ac}\bigr)>0.$$

The test requires positive length in every interval, not merely a point of $M_{\rm ac}$ there.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): the Borel measure has finite mass.
- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the transform is formed from the entire measure, not just its absolutely continuous part.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): essential closure is relative to ordinary length on the real line.
- [Lebesgue decomposition of a measure](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md): take the absolutely continuous summand in the decomposition with respect to length.
- [Essential range](../multiplication-operators-on-l/essential-range.md): for the identity coordinate and the measure $\mu_{\rm ac}$, an essential-range neighborhood is exactly an interval of positive $\mu_{\rm ac}$-mass. Teschl identifies this closed support with the spectrum of maximal coordinate multiplication on the absolutely continuous summand, (3.64)–(3.65) and (3.76)–(3.77).

## Proof depends on


- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md): the positive measure $\mu_{\rm ac}$ has a density with respect to $m$, so $m$-null measurable sets have zero $\mu_{\rm ac}$-mass. For an interval $I$, the carrier property gives $\mu_{\rm ac}(I)=\mu_{\rm ac}(I\cap M_{\rm ac})$. Minimality gives the converse null-set implication on $M_{\rm ac}$, hence $\mu_{\rm ac}(I)>0$ exactly when $m(I\cap M_{\rm ac})>0$.
- [Pointwise density bounds for the boundary imaginary part](../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/pointwise-density-tests-at-the-real-boundary/pointwise-density-bounds-for-the-boundary-imaginary-part.md): since $\mu$ is finite, for $\mu\ne0$ the transform $F$ is a Herglotz function with representing measure $\mu$, namely with $b=0$ and $a=\int_{\mathbb R}t/(1+t^2)\,d\mu(t)$; for $\mu=0$ all four terms of the bounds are zero.

## Expansion

Complete the minimal-support identification in (3.79) using Theorem 3.27 (p. 126) and the measure differentiation results it invokes from Appendix A (Theorems A.45 and A.46). Show that the symmetric interval density of the full measure converges Lebesgue-almost everywhere to the density of its absolutely continuous part. Use the pointwise boundary bounds to identify the finite-positive-limsup set, up to a Lebesgue-null set, with the set where that density is finite and positive. Deduce that the boundary set carries all of the absolutely continuous part and that on its Borel subsets, zero absolutely continuous mass is equivalent to zero Lebesgue measure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=128), second edition, AMS Graduate Studies in Mathematics 157, §3.2, (3.79), (3.82) and Lemma 3.14, (3.83), p. 116; the maximal coordinate multiplier and its spectrum are (3.64)–(3.65), p. 113, and its decomposition into spectral types is (3.74)–(3.77), pp. 114–115. For the minimal-support input see §3.4, Theorem 3.27, p. 126, and Appendix A, p. 338.
