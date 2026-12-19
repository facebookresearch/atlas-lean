# Negative-axis representation of the principal logarithm

For $z\in\mathbb C\setminus(-\infty,0]$, let $\operatorname{Log}z$ denote the logarithm whose imaginary part is the argument in $(-\pi,\pi)$. Its compensated Herglotz integral is

$$\operatorname{Log}z=\int_{-\infty}^{0}\left(\frac{1}{\lambda-z}-\frac{\lambda}{1+\lambda^2}\right)\,d\lambda.$$

In the convention $a+bz+\int((\lambda-z)^{-1}-\lambda/(1+\lambda^2))\,d\mu(\lambda)$, the data here are $a=b=0$ and Lebesgue measure on the negative half-line. The subtraction takes place **inside** the integral; neither summand alone is integrable there.

## Depends on

- [Principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md): the branch restricted to the slit plane.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the measure is ordinary length on the negative half-axis; whether zero is included does not change it.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate the complex-valued difference as one function.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the principal branch has derivative $1/z$ on the slit plane. For $s\ge0$, $s+z$ stays in this domain, so the same branch can be used from the finite lower endpoint up to the cutoff.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): after setting $s=-\lambda$, a primitive of the combined kernel is $\tfrac12\log(1+s^2)-\operatorname{Log}(s+z)$. Evaluate on the finite interval before passing to the limit.
- [Comparison test for improper integrals](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-integral-comparison-test.md): the combined integrand in $s$ equals $(s z-1)/((1+s^2)(s+z))$, whose modulus is bounded by a constant times $s^{-2}$ for large $s$.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): applied to the modulus of the combined integrand on $[0,R]$, the finite limit from the comparison test shows that it is integrable on the whole half-line.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the truncations to $[0,R]$ are dominated by that modulus, so the half-line integral is the limit of the finite-cutoff integrals as $R\to\infty$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=134), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, standard branch in the opening example on p. 120; representation convention in Theorem 3.20, (3.94)–(3.95), p. 121; logarithm identity in the example immediately following its proof on p. 122.
