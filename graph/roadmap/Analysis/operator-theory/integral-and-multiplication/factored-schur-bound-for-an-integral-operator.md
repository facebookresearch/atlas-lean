# Factored Schur bound for an integral operator

Let $(X,\mu)$ and $(Y,\nu)$ be $\sigma$-finite measure spaces, and let $1\le p\le\infty$ with $1/p+1/q=1$ (using $1/\infty=0$). Suppose the jointly measurable complex kernel $K$ has a majorant $|K(x,y)|\le A(x,y)B(x,y)$ with nonnegative measurable factors. Assume there are finite constants $C_A,C_B\ge0$ such that

$$\|A(x,\cdot)\|_{L^q(\nu)}\le C_A\quad\text{for }\mu\text{-almost every }x,\qquad \|B(\cdot,y)\|_{L^p(\mu)}\le C_B\quad\text{for }\nu\text{-almost every }y.$$

For $f\in L^p(Y,\nu)$ the formula $(Tf)(x)=\int_Y K(x,y)f(y)\,d\nu(y)$ converges absolutely for almost every $x$ and defines a bounded linear operator $L^p(Y,\nu)\to L^p(X,\mu)$ with $\|T\|\le C_AC_B$. The conjugate exponent occurs in the row bound, not in the domain of the operator.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): at an infinite exponent the section norm is an essential supremum; inputs and outputs are almost-everywhere classes.
- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md): this is the standing measure-space hypothesis of the source section.
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): use product measurability for the kernel and its two factors.

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $1<p<\infty$ apply Hölder in the input variable to $A(x,\cdot)$ and $B(x,\cdot)|f|$. The row bound controls the first factor uniformly in $x$ outside a null set.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): after taking the $p$th power, interchange the nonnegative integrals of $B(x,y)^p|f(y)|^p$. Now the column bound applies for almost every $y$. Finiteness gives absolute integrability of the defining rows for almost every output point.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound the modulus of the complex integral by its absolute integral.
- [Hölder's inequality with an essentially bounded factor](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): at the endpoints one factor is controlled by its essential supremum. The proof of these two cases is posed as an exercise in the proof of Lemma 0.36, p. 34; the endpoint arguments here are independent.

## Related topics

- [Schur test](../../../MeasureTheory/integration/lintegral-lintegral-mul-sq-le-of-kernel.md): the square-integrable case with $K_1=K_2=\sqrt{K}$ for a nonnegative kernel and equal row and column bounds.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=46), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.6, Lemma 0.36, (0.74)–(0.75), p. 34, with the σ-finite setting on p. 30. The proof on p. 34 treats the strictly intermediate exponents; both endpoints belong to the stated criterion, and their proof is posed as an exercise there.
- Pinned Mathlib: [measurability of a parameter-dependent section integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L74-L77). This supplies measurability rather than the operator bound.
