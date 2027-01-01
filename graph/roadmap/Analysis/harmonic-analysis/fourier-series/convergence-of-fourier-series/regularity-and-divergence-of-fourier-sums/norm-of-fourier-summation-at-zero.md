# Norm of the Fourier partial sum functional at zero

Let $X$ be the complex vector space of continuous $2\pi$-periodic functions $f:\mathbb R\to\mathbb C$ with the supremum norm. For $N\ge 0$ an integer, put $D_N(t)=\sum_{k=-N}^N e^{ikt}$. The functional $L_N:X\to\mathbb C$ given by $L_N(f)=S_N f(0)$ is bounded and complex linear, with

$$
\|L_N\|=\frac{1}{2\pi}\int_0^{2\pi}|D_N(t)|\,dt.
$$

## Depends on

- [Symmetric Fourier partial sums](../fourier-partial-sum.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Supremum norm of a continuous map on a compact space](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Interval integrability from continuity on the closed segment](interval-integrability-from-continuity-on-the-segment.md): each product of a continuous periodic function with a Fourier character is continuous on $[0,2\pi]$.
- [Interval integral of a finite sum](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/interval-integral-of-a-finite-sum.md): combine the finitely many coefficient integrals.
- [A constant left factor in an interval integral](constant-left-factor-in-an-interval-integral.md): for linearity over the complex numbers.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): apply this to $fD_N$ for normalized Lebesgue measure on $(0,2\pi]$.
- [Pointwise bound by the uniform norm](pointwise-bound-by-the-uniform-norm.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the continuous approximations to the sign of the kernel.

## Sources

- Paul Garrett, [*Fourier series, II*, §1](https://www-users.cse.umn.edu/~garrett/m/fun/notes_2012-13/05b_banach_fourier.pdf), University of Minnesota lecture notes, 25 September 2012, Corollary 1.0.1, proof, pp. 1–2. The norm uses the normalized measure of p. 1 throughout, including the sign approximation on p. 2.
