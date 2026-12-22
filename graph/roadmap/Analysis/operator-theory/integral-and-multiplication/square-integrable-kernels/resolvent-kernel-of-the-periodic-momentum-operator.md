# Resolvent kernel of the periodic momentum operator

In complex $L^2(0,2\pi)$ let $Af=-if'$ on the domain of absolutely continuous representatives on $[0,2\pi]$ with $f'\in L^2$ and $f(0)=f(2\pi)$. For $z\in\mathbb C\setminus\mathbb Z$, the bounded inverse of $A-zI$ satisfies

$$(A-zI)^{-1}g(x)=\int_0^{2\pi}G_z(x,t)g(t)\,dt,\qquad G_z(x,t)=e^{iz(x-t)}\begin{cases}-i/(1-e^{-2\pi iz}),&x<t,\\ i/(1-e^{2\pi iz}),&t<x.\end{cases}$$

The diagonal may be assigned any value, since it does not affect the integral. For an integer $n$, $e^{inx}$ is a nonzero periodic solution of $(A-nI)f=0$, so there is no inverse there; the spectrum is exactly $\mathbb Z$.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the periodic endpoint values belong to this representative.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use exponent two for Lebesgue measure on the interval.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the integrating factor for $f'=izf+ig$ is $e^{-izx}$. It gives $f(x)=e^{izx}(c+i\int_0^x e^{-izt}g(t)\,dt)$. Periodicity then forces $c=i(e^{-2\pi iz}-1)^{-1}\int_0^{2\pi}e^{-izt}g(t)\,dt$; splitting at $x$ yields the two displayed coefficients.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): apply the interval identity to the real and imaginary parts of the integrating-factor product. In the other direction $e^{-izt}g(t)$ is integrable on the finite interval; its primitive is absolutely continuous with the indicated derivative almost everywhere. Thus the constructed periodic function satisfies $f'=i(zf+g)\in L^2$. The homogeneous solution $ce^{izx}$ is periodic only for $c=0$ when $z\notin\mathbb Z$.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): for each fixed noninteger $z$ both coefficients are finite and the exponential is bounded on the square. Hence $G_z$ is square integrable and defines a bounded operator on complex $L^2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=96), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.4, differential-operator example, (2.78)–(2.83), p. 84, and the spectrum conclusion on p. 85; the periodic modes are also computed in §2.2, (2.39)–(2.40), p. 71.
- Pinned Mathlib: [periods of the complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L162-L166), [absolute continuity of an interval primitive for real integrands](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L451-L457), and [almost-everywhere differentiation of an interval primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean#L67-L73). Apply the real continuity result to the two components separately.
