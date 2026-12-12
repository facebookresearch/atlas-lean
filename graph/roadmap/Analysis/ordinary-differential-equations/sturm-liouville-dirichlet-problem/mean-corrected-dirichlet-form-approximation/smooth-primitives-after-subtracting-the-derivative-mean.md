# Smooth primitives after subtracting the derivative mean

Let $f\in H^1_0(0,\pi)$ with the endpoint-zero absolutely continuous representative. If $g_n$ are smooth functions on $[0,\pi]$ tending to $f'$ in $L^2(0,\pi)$, put

$$h_n(t)=g_n(t)-\frac1\pi\int_0^\pi g_n(y)\,dy,\qquad f_n(x)=\int_0^x h_n(t)\,dt.$$

Then $f_n$ are smooth with $f_n(0)=f_n(\pi)=0$, and converge to $f$ in energy norm: $(\|f_n-f\|_2^2+\|f'_n-f'\|_2^2)^{1/2}\to0$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Range of the Dirichlet form derivative](range-of-the-dirichlet-form-derivative.md): the target derivative already has mean zero, so removing the mean does not change its limit.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bound the change of the mean by the norm of the derivative error and the error of every primitive by the same norm times the square root of the interval length.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): recover the original endpoint-zero function by integrating its derivative from zero, on real and imaginary parts.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=91), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, converse approximation at the end of part (ii) of the example, across pp. 78–79, with (2.55); §2.7, (2.117)–(2.121), p. 95.
