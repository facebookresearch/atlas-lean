# Hopf bifurcation of positive states under delay

This page concerns a positive (dormant tumour) steady state of a delay model of tumour–immune interaction, in which immune stimulation responds to the tumour size a fixed time earlier. It asks how the stability of this state changes when the activation delay is treated as a bifurcation parameter.

**Model.** Let $x(t)$ be the non-dimensional level of immune effector cells and $y(t)$ the tumour size. Effector cells have background (native) supply $\omega>0$, turnover rate normalized to $1$ on the time scale $d>0$, stimulation strength $\rho>0$, and anti-immune (tumour-mediated inactivation) strength $\psi\ge0$. The stimulation responds to the tumour size a time $\tau\ge0$ earlier, the time needed to mount an immune response:

$$\frac{dx}{dt}=d\big(\omega-x(t)+\rho f(y(t-\tau))\,x(t)-\psi\,x(t)y(t)\big),\qquad \frac{dy}{dt}=y(t)\big(1-x(t)\big).$$

The stimulus $f$ satisfies the source's assumptions (A1)–(A7): $f$ is non-negative and Lipschitz on $[0,\infty)$; $f\le1$; $f(0)=0$, $\lim_{y\to\infty}f(y)=1$ and $f(1)=\tfrac12$; $f$ is increasing; $f$ is differentiable; $f$ has at most one inflection point; and $f\in C^2$. As throughout the source, $\omega+\rho>1$. Initial data are nonnegative continuous functions on $[-\tau,0]$.

**Positive steady states.** Every positive steady state has the form $(1,\zeta)$, where $\zeta>0$ solves $\omega-1+\rho f(\zeta)-\psi\zeta=0$. At such a state let $\gamma_f=\rho f'(\zeta)>0$, and define

$$\eta=\frac{-\big(2d\zeta\psi+(d\omega)^2\big)+\sqrt{(d\omega)^4+4d^3\zeta\psi\omega^2+4(d\zeta\gamma_f)^2}}{2},\qquad \tau_{cr}=\frac{1}{\sqrt\eta}\arccos\Big(\frac{\eta+d\zeta\psi}{d\zeta\gamma_f}\Big).$$

**Theorem.** Let $(1,\zeta)$ be a positive steady state. If $\psi>\gamma_f$, then $(1,\zeta)$ is unstable for all $\tau\ge0$. If $\psi<\gamma_f$, then $(1,\zeta)$ is locally asymptotically stable for $\tau=0$. It stays stable for $\tau<\tau_{cr}$ and becomes unstable for $\tau>\tau_{cr}$, and at $\tau=\tau_{cr}$ a Hopf bifurcation produces periodic solutions with period $2\pi/\sqrt{\eta}$.

## Remarks

The source's claims beyond the statement above. A locally stable limit cycle can occur around the dormant tumour steady state; such oscillations correspond to a tumour that grows and shrinks with no additional treatment (Piotrowska, Section 5). The solutions of the non-scaled model are fitted to experimental data for BCL$_1$ lymphoma in control (BALB/c) and chimeric mice (Piotrowska, Section 4.1 and Section 4.3).

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Sources

- M. J. Piotrowska, "An immune system–tumour interactions model with discrete time delay: model analysis and validation", arXiv:1505.02030 (2015), version 2, Section 2 (assumptions (A1)–(A7)), Section 3 (system (3.1)–(3.2)), Section 3.1, Theorem 3.3 and (3.4), Section 4.1, Section 4.3, Section 5, <https://doi.org/10.48550/arXiv.1505.02030>.
