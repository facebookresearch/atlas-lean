# Kinetic cost of a prescribed circle current

On a circle of length $L>0$ fix a twist $\theta\in\mathbb R$ and a density $\rho=f^2$, where $f\in H^1(0,L)$ is periodic, its continuous representative is strictly positive, and $\int_0^L\rho\,dx=1$. Prescribe a **real current profile** $j\in X=L^2((0,L),dx/\rho;\mathbb R)$, not merely its integral. Use ordinary length. For a normalized wave $\psi\in H^1$ with $\psi(L)=e^{i\theta}\psi(0)$, the density, current and kinetic energy in this convention are $|\psi|^2$, $\operatorname{Im}(\bar\psi\psi')$ and $\int|\psi'|^2dx$. For a positive trace-one density operator of finite kinetic energy, average these quantities over an ensemble of normalized twisted $H^1$ waves with finite weighted derivative energy. These quantities do not depend on the ensemble chosen. States outside this energy class have cost $+\infty$; no derivative current is required of an arbitrary trace-class operator. Constraints on both fields are almost everywhere; the component waves need **not** have the prescribed density or current.

Write

$$I=\int_0^L\rho^{-1}dx,\quad C=\int_0^L j/\rho\,dx,\quad (C-\theta)/(2\pi)=k+\delta,\quad k\in\mathbb Z,\quad 0\le\delta<1.$$

For a pure state the constraints are feasible exactly when $\delta=0$. Its energy then equals $E_f+\|j\|_X^2$, with $E_f=\int|f'|^2dx$; elsewhere put the pure cost $P(j)=+\infty$. Every $j\in X$ is feasible for a mixed state. Its **least** energy is

$$M(j)=E_f+\|j\|_X^2+\frac{(2\pi)^2}{I}\,\delta(1-\delta).$$

This is the convex envelope of $P$ on the entire real Hilbert space $X$, and equals $P^{**}$ in its norm topology. To write the unique minimizing density operator set

$$s(x)=I^{-1}\int_0^x\rho^{-1}du,\qquad \gamma(x)=\int_0^x j/\rho\,du-(C-\theta)s(x),\qquad \psi_m(x)=f(x)e^{i\gamma(x)+2\pi i m s(x)}.$$

With $P_{\psi}$ the orthogonal projection onto a normalized wave, the minimizer is $\Gamma_*=(1-\delta)P_{\psi_k}+\delta P_{\psi_{k+1}}$. Its rank is one at integral winding and two otherwise. Its two displayed waves need not be orthogonal. For every compatible finite-energy state $\Gamma$, put $D=I(E(\Gamma)-M(j))/(2\pi)^2$. With $g_m=\rho^{-2}\psi_m$ and $p_m=I^{-2}\langle g_m,\Gamma g_m\rangle$ for $m\in\mathbb Z$, the deficit is the series $D=\sum_{m\in\mathbb Z}(m-k)(m-k-1)p_m$ of nonnegative terms, and

$$\|\Gamma-\Gamma_*\|_1\le \min(2,9\sqrt D).$$

Here $\|\cdot\|_1$ is trace norm. The exponent $1/2$ is sharp even at fixed constant density, fixed nonintegral circulation and fixed current profile; no optimality is claimed for the factor nine.

## Depends on

- [Fenchel biconjugate](fenchel-biconj.md): the biconjugate $P^{**}$ on the real Hilbert space $X$ with its norm topology.
- [Sobolev space $H^1(U)$](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): the space $H^1(0,L)$ of $f$ and of the waves $\psi$.
- [Trace-class operators on an arbitrary Hilbert space](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md): positive trace-one density operators and the trace norm $\|\cdot\|_1$.

## Proof depends on

- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): the square root of a density operator.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): absolutely continuous representatives of $H^1$ functions on an interval.
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): Parseval's identity on the circle.
- [Fenchel–Moreau theorem](fenchel-moreau.md): identification of the biconjugate.

## Expansion

A good expansion links:

- a page defining the weighted space $L^2((0,L),dx/\rho)$;
- a page defining the convex envelope of a function as its greatest convex minorant;
- a page on density operators of finite kinetic energy on a circle, with their density and current;
- a page stating the product rule and the chain rule with a $C^1$ change of variable for $H^1$ functions on an interval;
- a page stating the Fourier characterization of periodic $H^1$ functions (derivative coefficients $2\pi i m\,c_m$);
- a page stating that $\|AB^*\|_1\le\|A\|_{\rm HS}\|B\|_{\rm HS}$ for Hilbert–Schmidt operators $A,B$;
- a page stating that a rank-one operator $uv^*$ has trace norm $\|u\|\|v\|$ (posed as an exercise in Teschl, Problem 4.8, printed p. 139).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=75), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.1)–(2.2) and (2.5), printed pp. 63–64, for the wave density, normalization and expectation conventions; §8.1, (8.3)–(8.4), printed pp. 207–208, for the translation-generator sign of momentum. The main result is derived here.
