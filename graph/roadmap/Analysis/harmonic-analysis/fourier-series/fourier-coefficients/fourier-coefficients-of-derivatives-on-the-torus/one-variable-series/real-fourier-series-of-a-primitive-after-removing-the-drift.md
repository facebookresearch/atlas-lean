# Termwise integration of a real Fourier series

Let $L>0$ and let $f$ be a piecewise smooth real function of period $2L$. On each open piece of a finite partition of a period, $f$ is continuously differentiable and $f$ and $f'$ have finite limits at the ends of the piece. Write $q_n=n\pi/L$. In the real Fourier series of $f$, let $a_n$ multiply $\cos(q_nt)$ and $b_n$ multiply $\sin(q_nt)$ for $n\ge1$, and let $a_0/2$ be the constant term.

Up to the choice of an additive constant $C$, an indefinite integral of $f$ is

$$F(t)=\frac{a_0}{2}t+C+\sum_{n=1}^{\infty}\left(\frac{a_n}{q_n}\sin(q_nt)-\frac{b_n}{q_n}\cos(q_nt)\right).$$

Here $F$ is continuous on the whole real line: $F(t)-F(0)=\int_0^t f(u)\,du$. Its derivative equals $f(t)$ at every continuity point of $f$. The nonconstant modes are periodic, so $F$ is $2L$-periodic when $a_0=0$.

The coefficients are $a_n=L^{-1}\int_{-L}^L f(t)\cos(n\pi t/L)\,dt$ for $n\ge0$ and $b_n=L^{-1}\int_{-L}^L f(t)\sin(n\pi t/L)\,dt$ for $n\ge1$ (Lebl, p. 208).

## Depends on

- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the variable upper limit defines the primitive, including for $t<0$.
- [Is Piecewise Continuous](../../../../../../Biology/systems-biology/cell-and-tissue-dynamics/cellular-and-biochemical-dynamics/optimal-enzyme-allocation-in-metabolic-pathways/is-piecewise-continuous.md): for real data, the finite-partition condition applies to both $f$ and its derivative on the pieces, not to a global derivative at jumps.
- [Symmetric Fourier partial sums](../../../convergence-of-fourier-series/fourier-partial-sum.md): pair the positive and negative modes in the real trigonometric series, rescaling the argument for period $2L$.
- [Convergence of a series in order](../../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): the positive-frequency pairs are summed in increasing order.

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): for locally integrable piecewise smooth data, the indefinite integral has derivative $f(t)$ wherever $f$ is continuous.
- [Fourier coefficients from an integrable right derivative](../../../convergence-of-fourier-series/fourier-coefficients-from-an-integrable-right-derivative.md): use the continuous periodic primitive of $f-a_0/2$ and its right derivatives, including at jumps of $f$.
- [Uniform Fourier convergence for periodic Lipschitz functions](../../../convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/uniform-fourier-convergence-for-periodic-lipschitz-functions.md): after rescaling to period $2\pi$, recover that primitive from the symmetric partial sums.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.12 (11 December 2026), §4.3.3, Theorem 4.3.3 and the following paragraph, p. 212 (integrated series, derivative at continuity points and the constant mode); §4.3.2, p. 211 (piecewise smoothness and Theorem 4.3.1); §4.3.1, p. 208 (period rescaling and coefficients).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Function.Periodic.intervalIntegral_add_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean#L344) (the integral over a period is independent of its starting point), [`intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L857) with the [right-hand filters](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L227) and [`HasDerivWithinAt.mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L370) (the right limit of the integrand gives the right derivative of its primitive).
