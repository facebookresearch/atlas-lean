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

- [Derivative function of a sealed-end mode](../../../../../../Biology/mathematical-neuroscience/membranes-excitability-and-single-neurons/time-dependent-passive-cable-equation/deriv-cos-mode.md) and [Pointwise derivative of a Dirichlet sine eigenfunction](../../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-has-deriv-at.md): the elementary primitives of the two nonconstant modes divide by $q_n$; integrating a sine introduces the minus sign.
- [Derivative of an interval integral at the upper endpoint](../../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): for locally integrable piecewise smooth data, the indefinite integral has derivative $f(t)$ wherever $f$ is continuous.

## Expansion

Supply the justification for integrating the infinite Fourier series, rather than only its finite partial sums, under Lebl’s hypotheses in §4.3.3, Theorem 4.3.3, p. 212.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.3.3, Theorem 4.3.3 and the paragraph on the constant mode and periodicity, p. 212; §4.3.2, p. 211, for piecewise smoothness; §4.3.1, p. 208, for the period and coefficients.
