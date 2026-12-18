# Polynomial smoothing of data vanishing at the endpoints

Let $I=[-1/2,1/2]$ and let $f:I\to\mathbb C$ be continuous and zero at both endpoints. For $n\ge1$ define

$$I_n=\int_{-1}^{1}(1-t^2)^n\,dt=\frac{2^{2n+1}(n!)^2}{(2n+1)!},\qquad P_n(x)=\frac1{I_n}\int_{-1/2}^{1/2}(1-(x-y)^2)^n f(y)\,dy.$$

Each $P_n$ is a polynomial in $x$, and $P_n\to f$ uniformly on $I$. The normalization is over $[-1,1]$, the interval of differences of points of $I$; it is not a normalization of the truncated integral separately at each $x$.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the polynomial coefficients can be obtained by integrating finitely many continuous moment functions on $I$.

## Proof depends on

- [Uniform continuity of a function on a subset](../../../../Topology/uniform-spaces/uniform-spaces-and-uniform-continuity/uniform-continuity-real.md): continuity on the compact interval gives a single modulus of continuity for the near-diagonal estimate. Since $f$ vanishes at both endpoints, the same modulus bounds $|f(x)|$ near either endpoint.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): apply the product rule and the fundamental theorem to integrate the polynomial factors by parts on $[-1,1]$. Teschl repeatedly transfers a power from $1-t$ to $1+t$; the boundary terms vanish at each transfer. This yields the displayed factorial normalization.
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): for $0<\delta<1$ the integral outside $(-\delta,\delta)$ of the normalized kernel is at most $2(1-\delta^2)^n/I_n$. The lower bound $I_n\ge 2/(2n+1)$ follows by integrating $(1-t^2)^n\ge(1-|t|)^{2n}$ on $[-1,1]$. The tail bound tends to zero.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): split the difference at $|x-y|=\delta$. The near part is bounded by the modulus of continuity, uniformly in $x$; the far part by $2\|f\|_\infty$ times the tail mass. For the missing mass at the interval edge, either $x$ is within $\delta$ of an endpoint, where $|f(x)|$ is small, or the shifted integration interval contains $[-\delta,\delta]$. The kernel is nonnegative on this interval of differences. Expanding its finite power before integrating gives polynomiality.

## Related topics

- [Integral of $x^r (1 - x)^r$ over $[0, 1]$](../../../special-functions/gamma-function/beta-integral-for-equal-natural-powers/integral-pow-one-sub-pow.md): after the substitution $t=2s-1$, this gives an independent check of $I_n$, not the normalization proof printed on p. 19.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=31), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.2, Lemma 0.19, (0.33)–(0.35), pp. 18–19, and the explicit normalized polynomial kernel and its integral in the proof of Theorem 0.20, p. 19. The beta integral is an alternative check of the normalization; the source computes it by repeated integration by parts.
- Pinned Mathlib: [uniform continuity of a continuous function on a compact set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/HeineCantor.lean#L50-L53), for the modulus of continuity on the closed interval. For the interval integration-by-parts step see [the product formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L141-L145), applied to real polynomials.
