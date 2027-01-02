# Planar Ladyzhenskaya inequality for zero-trace fields

Let $U\subseteq\mathbb R^2$ be open and $m\ge 1$ an integer. For $u,w\in H^1_0(U;\mathbb R^m)$,

$$
\int_U |u|^2|w|^2\,dx
\le \|u\|_2\|\partial_1 u\|_2\,\|w\|_2\|\partial_2 w\|_2.
$$

In particular, every such $u$ belongs to $L^4(U;\mathbb R^m)$ and satisfies

$$
\|u\|_4^4 \le \tfrac12\|u\|_2^2\|\nabla u\|_2^2.
$$

All norms are on $U$. The derivatives are weak, the pointwise norm on fields is Euclidean and the one on gradients is Frobenius.

## Depends on

- [Sobolev space $H^1_0(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for $|\varphi(x)|^2=\int_{-\infty}^{x_1}\partial_1|\varphi|^2$ along a coordinate line, for compactly supported smooth $\varphi$, integrating over a bounded interval outside of which $\varphi$ vanishes.
- [Derivative of a product of functions with values in a normed algebra](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for $\partial_1|\varphi|^2=2\,\varphi\cdot\partial_1\varphi$ componentwise.
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), in $\mathbb R^m$, for $|\varphi\cdot\partial_1\varphi|\le|\varphi|\,|\partial_1\varphi|$.
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md), for integrating the coordinate-line bounds over $\mathbb R^2$.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for integrating the vertical-line bound in the other order.
- [Hölder's inequality for nonnegative functions](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), with exponents $2$ and $2$, for $\int|\varphi|\,|\partial_i\varphi|\le\|\varphi\|_2\|\partial_i\varphi\|_2$ and for the $L^1$ convergence of $|u_n|^2|w_n|^2$.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md), with $p=4$, for the limit of an $L^4$-Cauchy sequence of test functions.
- [Triangle inequality for the $L^p$ seminorm](../../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md), with $p=2$ and $p=4$, for convergence of the norms and boundedness of $\||u_n|+|u|\|_4$.
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md), for test functions on $U$ as smooth compactly supported functions on $\mathbb R^2$ vanishing off $U$, which gives the zero extension.
- [An almost everywhere convergent subsequence from convergence in measure](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md), applied after $L^2$ and $L^4$ convergence, which imply convergence in measure (plain text; Mathlib, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, with $p=2$ and $p=4$).
- [Twice a product is at most the sum of the squares](../../../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/order-compatibility-for-semirings/twice-a-product-and-the-sum-of-squares.md), for $2\|\partial_1u\|_2\|\partial_2u\|_2\le\|\partial_1u\|_2^2+\|\partial_2u\|_2^2$.
- The pointwise bound $\bigl||a|-|b|\bigr|\le|a-b|$ in $\mathbb R^m$ (plain text).
- [Uniqueness of a Hausdorff limit](../../../../sequences-and-series/limits-of-real-sequences/unique-limit.md): at almost every point the two almost-everywhere limits coincide, identifying the $L^4$ limit with $u$.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md), with the integral of a difference (Mathlib, `MeasureTheory.integral_sub`): $L^1$ convergence of $|u_n|^2|w_n|^2$ gives convergence of the integrals.

## Expansion

- Formalize the statement.

## Sources

- [Sobolev space $H^1_0(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md), for the closure convention only. The two-field estimate and the stated constant are derived here.
