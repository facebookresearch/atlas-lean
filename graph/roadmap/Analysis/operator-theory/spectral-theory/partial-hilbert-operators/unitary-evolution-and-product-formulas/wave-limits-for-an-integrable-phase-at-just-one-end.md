# One-sided wave limits for a gauged translation

On $L^2(\mathbb R;\mathbb C)$ with Lebesgue measure, let $D=-i\,d/dx$ and $H=D+M_V$ have domain $H^1(\mathbb R;\mathbb C)$, where $M_V$ is multiplication by a real $V\in L^\infty(\mathbb R)$. Write $F(x)=\int_0^x V(s)\,ds$.

For each sign separately, the strong limit

$$
\Omega_\pm=\operatorname{s-lim}_{t\to\pm\infty}e^{itH}e^{-itD}
$$

exists on all of $L^2$ if and only if $F_\pm=\lim_{x\to\pm\infty}F(x)$ exists as a finite real number. Strong convergence means convergence in $L^2$ on each fixed input. The integral at that end need not converge absolutely, and no limit at the other end is required.

Whenever it exists, $\Omega_\pm$ is unitary and acts by

$$
(\Omega_\pm f)(x)=e^{i(F_\pm-F(x))}f(x)\quad\text{almost everywhere}.
$$

If both limits exist, the scattering operator is

$$
\Omega_+^*\Omega_-=e^{i(F_--F_+)}I,
$$

where $I$ is the identity on $L^2$. In either time direction, convergence in operator norm is possible only if $V=0$ almost everywhere.

## Depends on

- [Sobolev space on Euclidean space](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use $k=1$, $p=2$ on the line for the real and imaginary parts.
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)
- [Strong convergence of bounded operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/strong-convergence-of-operators.md): convergence on each vector, here along a real time parameter.

## Proof depends on

- [Gauge conjugation for bounded measurable transport potentials](gauge-conjugation-for-bounded-measurable-transport-potentials.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Fibres of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md)
- [Norm of an L² multiplication operator with measurable multiplier](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)
- [Almost-everywhere derivative of a Banach-valued interval integral](../../../../real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md)

## Sources

The one-sided criterion, including conditional convergence and necessity, and the obstruction to norm convergence are derived here. The scattering formula is derived from the wave multipliers.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=295), AMS Graduate Studies in Mathematics 157 (2014), §12.1, (12.1)–(12.4), pp. 283–284, and (12.9), p. 284, for wave and scattering operators (not read; unverified).
- S. Richard, *Operator theory on Hilbert spaces*, Nagoya, Spring Semester 2026 (28 June 2026), Definition 5.2.1, (5.7), p. 68, for the order of the evolution operators, Example 5.2.8, p. 72, for the wave multipliers in the integrable case, and Definition 5.3.1, p. 73, for the scattering convention (not read; unverified).
