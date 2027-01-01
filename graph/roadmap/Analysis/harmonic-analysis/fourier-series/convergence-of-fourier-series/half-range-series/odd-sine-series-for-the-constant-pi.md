# Odd-harmonic sine series for the constant $\pi$

For each $x$ with $0<x<\pi$, the partial sums in increasing frequency satisfy

$$
\lim_{N\to\infty}\sum_{\substack{1\le n\le N\\ n\ \mathrm{odd}}}\frac{4}{n}\sin(nx)=\pi.
$$

## Depends on

- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): put zero at the even frequencies and sum through frequency $N$.

## Proof depends on

- [Half-range Fourier series by odd and even reflection](sine-and-cosine-expansions-of-reflected-interval-data.md): take $L=\pi$ and $f(t)=\pi$. The odd reflection is continuous at each point of the open interval, so the sine series converges there to $\pi$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for the coefficient $2\int_0^\pi\sin(nt)\,dt$ use the primitive $-2\cos(nt)/n$. The result $2(1-(-1)^n)/n$ vanishes for even $n$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://github.com/jirilebl/diffyqs/releases/download/v6.11/diffyqs.pdf), ed. 6, version 6.11 (18 May 2026), §4.9, Example 4.9.1, first display on p. 261, for the identity. See also §4.4, Theorem 4.4.1, p. 220, for the odd-reflection coefficients and §4.3, Theorem 4.3.1, p. 211, for pointwise convergence.
- Mathlib, [`integral_sin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L315-L319) and [`Real.cos_nat_mul_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L384-L386), for the integral and endpoint values.
