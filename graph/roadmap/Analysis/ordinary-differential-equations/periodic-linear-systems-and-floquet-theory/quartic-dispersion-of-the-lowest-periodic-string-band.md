# Quartic dispersion of the lowest periodic string band

Let $p,\rho$ be positive real measurable functions of period $L>0$, bounded above and bounded away from zero. Write $\lambda_1(\theta)$ for the lowest cell eigenvalue of $-(p u')'=\lambda\rho u$ with Floquet phase $\theta\in[-\pi,\pi]$: the displacement $u$ and the flux $pu'$ at $L$ are $e^{i\theta}$ times their values at zero, where the equation means that $u$ is absolutely continuous and $pu'$ agrees almost everywhere with an absolutely continuous function whose derivative is $-\lambda\rho u$ almost everywhere, and the flux is that function. Equivalently, minimize $\int_0^L p|u'|^2/\int_0^L\rho |u|^2$ over nonzero complex-valued $u$ on $[0,L]$ whose real and imaginary parts lie in $H^1((0,L))$ (the case $n=1$, $U=(0,L)$), each taken in its continuous representative, with $u(L)=e^{i\theta}u(0)$. The phase is the total phase across one period, not the phase per unit length.

Put $A=\int_0^L p^{-1}dx$, $M=\int_0^L\rho\,dx$. Change to the unit resistance coordinate $s(x)=A^{-1}\int_0^x p^{-1}dx$, with inverse $x(s)$, and define

$$
 m(s)=\frac{A}{M}p(x(s))\rho(x(s)),\quad G(s)=\int_0^s (m(v)-1)\,dv,\quad V=\int_0^1\left|G(s)-\int_0^1 G(v)\,dv\right|^2ds.
$$

For $|\theta|\le1$ the long-wave expansion has the absolute remainder bound

$$
 \left|AM\lambda_1(\theta)-\theta^2+V\theta^4\right|\le 2|\theta|^6.
$$

In particular the quartic coefficient of $AM\lambda_1$ is nonpositive. It is zero if and only if $p\rho$ is constant almost everywhere, i.e. the string impedance $\sqrt{p\rho}$ is matched throughout the cell. For every $0<|\theta|\le\pi$ one has $0<AM\lambda_1(\theta)\le\theta^2$, with equality in the upper bound at any such phase if and only if the impedance is matched. At phase zero the lowest eigenvalue is always zero.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Sobolev space $H^1(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on

- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md)
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Expansion

A good expansion links:

- the one-dimensional characterisation of $H^1((0,L))$: a real function lies in it if and only if it has an absolutely continuous representative with square-integrable derivative (no page yet);
- the change to the resistance coordinate $s$, which turns the cell problem with phase $\theta$ into $y'=w$, $-w'=AM\lambda\,m\,y$ on $[0,1]$ with the same phase conditions (no page yet);
- the variational characterisation of the lowest cell eigenvalue: the quotient attains its infimum over the phase-$\theta$ class, and every minimizer is a cell eigenfunction (no page yet);
- the trace equation: the transfer matrix of $y'=w$, $-w'=z\,m\,y$ over $[0,1]$ has determinant one, so its trace is $2\cos\theta$ at $z=AM\lambda_1(\theta)$ (no page yet);
- the expansion of that trace as $2-z+\bigl(\frac1{12}-V\bigr)z^2+O(|z|^3)$ for $|z|\le1$ (no page yet);
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md);
- [Stability of Hill's equation from its discriminant](stability-of-hill-s-equation-from-its-discriminant.md);
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=25), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.1, Example 1.4.1, (1.4.1), printed p. 15, for the string equation with tension and density (constant there); §4.2.1, Example 4.2.5, printed pp. 134–135, for quasiperiodic conditions on a cell.

The main result is derived here.
