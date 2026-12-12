# Heller Thawed Gaussian Wavepacket Theorem

For potentials that are polynomials of degree at most two, a Gaussian wavepacket with complex symmetric width matrix solves the time-dependent Schroedinger equation exactly when its center follows Hamilton's equations, its width obeys a matrix Riccati equation and its phase accumulates the classical action.

Let $d\ge1$, $\hbar>0$, let $M\in\mathbb{R}^{d\times d}$ be symmetric positive definite, let $V:\mathbb{R}^d\to\mathbb{R}$ be a polynomial of degree at most $2$, and let $H=-\tfrac{\hbar^2}{2}\nabla\cdot M^{-1}\nabla+V$ on $L^2(\mathbb{R}^d)$ (essentially self-adjoint on the Schwartz space). Let $q_0,p_0\in\mathbb{R}^d$, $\gamma_0\in\mathbb{C}$, and let $A_0\in\mathbb{C}^{d\times d}$ be symmetric with $\mathrm{Im}\,A_0$ positive definite. Let $(q_t,p_t)$ solve $\dot q_t=M^{-1}p_t$, $\dot p_t=-\nabla V(q_t)$, let $A_t$ solve the matrix Riccati equation

$$
\dot A_t=-A_tM^{-1}A_t-V''(q_t),
$$

and let

$$
\dot\gamma_t=\tfrac12p_t^{T}M^{-1}p_t-V(q_t)+\frac{i\hbar}{2}\,\mathrm{tr}\bigl(M^{-1}A_t\bigr).
$$

Then $A_t$ exists for all $t\in\mathbb{R}$, stays symmetric with $\mathrm{Im}\,A_t$ positive definite, and

$$
\psi(x,t)=\exp\Bigl\{\frac{i}{\hbar}\Bigl[\tfrac12(x-q_t)^{T}A_t(x-q_t)+p_t^{T}(x-q_t)+\gamma_t\Bigr]\Bigr\}
$$

is the unique solution of $i\hbar\,\partial_t\psi=H\psi$ with initial value $\psi(\cdot,0)$; in particular $\|\psi(\cdot,t)\|_{L^2}$ is constant. For a general $V\in C^2(\mathbb{R}^d;\mathbb{R})$ along a classical trajectory defined for all $t$, the same ansatz with the same equations is the exact solution of the Schroedinger equation with the time-dependent locally harmonic potential $V(q_t)+\nabla V(q_t)^{T}(x-q_t)+\tfrac12(x-q_t)^{T}V''(q_t)(x-q_t)$, and therefore preserves the $L^2$ norm.

## Context

Heller's thawed Gaussian approximation is the founding method of time-dependent semiclassical molecular dynamics and of the time-dependent approach to electronic and vibrational spectra, where absorption and Raman spectra are computed from wavepacket autocorrelation functions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $\psi=e^{i\Phi/\hbar}$ with $y=x-q_t$, one has $H\psi=\bigl[\tfrac12\nabla\Phi^{T}M^{-1}\nabla\Phi-\tfrac{i\hbar}{2}\mathrm{tr}(M^{-1}\nabla^2\Phi)+V\bigr]\psi$ with $\nabla\Phi=A_ty+p_t$, and the exact second-order Taylor expansion of $V$ about $q_t$ reduces $i\hbar\partial_t\psi=H\psi$ to matching the coefficients of the quadratic, linear and constant terms in $y$, which are exactly the Riccati, Hamilton and phase equations. Global existence and positivity of $\mathrm{Im}\,A_t$ follow from the representation $A_t=P_tQ_t^{-1}$, where $(Q_t,P_t)$ solves the linearized Hamilton equations, together with conservation of the symplectic and Hermitian forms $Q^{T}P-P^{T}Q=0$ and $Q^{*}P-P^{*}Q=Q_0^{*}P_0-P_0^{*}Q_0$, which keep $Q_t$ invertible. Uniqueness follows from self-adjointness of $H$ and Stone's theorem. Prerequisites include matrix Riccati equations, the linearized Hamiltonian flow and its invariants, Gaussian integrals, and essential self-adjointness for quadratic potentials.

## Sources

- [E. J. Heller, Time-dependent approach to semiclassical dynamics, J. Chem. Phys. 62, 1544-1555 (1975)](https://doi.org/10.1063/1.430620)
