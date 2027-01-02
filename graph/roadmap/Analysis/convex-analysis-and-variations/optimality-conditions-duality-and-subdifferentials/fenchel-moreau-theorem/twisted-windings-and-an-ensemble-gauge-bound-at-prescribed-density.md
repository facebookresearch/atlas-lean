# Twisted windings and an ensemble gauge bound at prescribed density

Fix a circle of length $L>0$, a twist $\theta\in\mathbb R$ and a density $\rho=f^2$, where $f$ is real, periodic, strictly positive and in $H^1(0,L)$, with $\int_0^L\rho\,dx=1$. Here $H^1$ functions are absolutely continuous on $[0,L]$ with square-integrable derivative. All integrals use ordinary length. A wave is a complex $H^1$ function with $\psi(L)=e^{i\theta}\psi(0)$ and $\int_0^L|\psi|^2\,dx=1$. Set

$$
E(\psi)=\int_0^L|\psi'|^2\,dx,\qquad
p(\psi)=\operatorname{Im}\int_0^L\overline{\psi}\,\psi'\,dx.
$$

An ensemble consists of finitely or countably many such waves, not necessarily orthogonal, with weights $\lambda_j\ge 0$ summing to one. Require

$$
\sum_j\lambda_j|\psi_j|^2=\rho,\qquad
E=\sum_j\lambda_j E(\psi_j)<\infty,\qquad
p=\sum_j\lambda_j p(\psi_j).
$$

The density constraint is on the mixture, not on each wave. Only the mean momentum $p$ is prescribed, not the current at each point. Put

$$
E_f=\int_0^L|f'|^2\,dx,\quad s(x)=\int_0^x\frac{du}{\rho(u)},\quad
I=s(L),\quad \alpha_k=\theta+2\pi k\quad(k\in\mathbb Z).
$$

**Pure states.** A wave of density $\rho$ has the form $f e^{i\phi}$ with an absolutely continuous real phase. Its winding index $k$ satisfies $\phi(L)-\phi(0)=\alpha_k$. If $I>L^2$, the least energy at any real momentum $p$ and index $k$ is

$$
P_k(p)=E_f+p^2+\frac{(\alpha_k-Lp)^2}{I-L^2}.
$$

It is attained uniquely up to a constant phase, with

$$
\phi'(x)=p+\frac{\alpha_k-Lp}{I-L^2}\left(\frac1{\rho(x)}-L\right)
\quad\text{almost everywhere}.
$$

The pure minimum is $\min_k P_k(p)$, allowing both nearest indices when $Lp$ is midway between two successive $\alpha_k$. Always $I\ge L^2$, with equality exactly for $\rho=1/L$. In that case index $k$ forces $p=\alpha_k/L$, and the minimum $p^2$ is attained only by $L^{-1/2}e^{ipx}$ up to phase.

**Ensembles.** For every real $b$, including in the constant-density case,

$$
E\ge E_f+2bp-b^2+\frac1I\min_{k\in\mathbb Z}(\alpha_k-bL)^2.
$$

Write $A_b$ for the set of minimizing indices in this last expression. For $\Psi(x)=(\sqrt{\lambda_j}\psi_j(x))_j$, equality holds exactly when there are constant coefficient vectors $v_k$ in the complex square-summable sequence space of the ensemble such that

$$
\frac{e^{-ibx}\Psi(x)}{f(x)}=
\sum_{k\in A_b}v_k\exp\!\left(i\frac{\alpha_k-bL}{I}s(x)\right).
$$

The left side has norm one. At a tie the two adjacent modes are both allowed, including a zero coefficient for either one.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md) and [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for $H^1$ and the coefficient space with counting measure.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md) for the phase and integration by parts in real and imaginary components.
- [Nearest-point criterion on a convex set](../../../hilbert-spaces/hilbert-projection-theorem/nearest-point-criterion-on-a-convex-set.md) in $L^2(\rho\,dx)$ and [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md).
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md) for sums of squared coordinate norms.
- [Strict derivative of the squared norm](../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md) for the unit vector in the new coordinate.
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md) and [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md) for the periodic functions obtained by removing the twist.

## Expansion

Treat the two phase constraints separately from the ensemble density constraint. Establish the derivative coefficient formula for twisted $H^1$ functions on $[0,I]$, including zero frequency. Justify summation over countably many amplitudes and identify the full equality space at a frequency tie.

## Sources

The winding minima and gauge bound are derived here. For conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=75), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.1)–(2.2) and (2.5), pp. 63–64, for density, normalization and expectation; Problem 2.31, p. 96, for the absolutely continuous representative; §8.1, (8.3)–(8.4), pp. 207–208, for translation and the sign of momentum (not read; unverified).
