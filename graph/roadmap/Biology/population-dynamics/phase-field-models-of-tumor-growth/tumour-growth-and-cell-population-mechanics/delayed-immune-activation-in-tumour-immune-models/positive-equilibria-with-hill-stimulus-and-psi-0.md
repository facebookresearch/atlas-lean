# Positive equilibria with Hill stimulus and psi = 0

This page concerns the positive steady states of a tumour–immune model when the tumour does not inactivate effector cells and the immune stimulus is a Hill function. It asks how many positive steady states exist, depending on the native immunity, and where they lie.

**Model.** Let $x(t)$ be the non-dimensional level of immune effector cells and $y(t)$ the tumour size. Effector cells have background (native) supply $\omega>0$, turnover rate normalized to $1$ on the time scale $d>0$, stimulation strength $\rho>0$, and anti-immune (tumour-mediated inactivation) strength $\psi\ge0$. The stimulation responds to the tumour size a time $\tau\ge0$ earlier, the time needed to mount an immune response:

$$\frac{dx}{dt}=d\big(\omega-x(t)+\rho f(y(t-\tau))\,x(t)-\psi\,x(t)y(t)\big),\qquad \frac{dy}{dt}=y(t)\big(1-x(t)\big).$$

The Hill stimulus is $f(y)=y^\alpha/(1+y^\alpha)$ with $\alpha\ge1$. As throughout the source, $\omega+\rho>1$.

A positive steady state is a constant solution with both components positive. Every positive steady state has the form $(1,\zeta)$, where $\zeta>0$ solves $\omega-1+\rho f(\zeta)-\psi\zeta=0$.

**Proposition.** For $\psi=0$ and the Hill stimulus there is no positive steady state if $\omega>1$. If $\max\{0,1-\rho\}<\omega<1$ there is exactly one, with $\zeta=\big(\frac{1-\omega}{\rho+\omega-1}\big)^{1/\alpha}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. J. Piotrowska, "An immune system–tumour interactions model with discrete time delay: model analysis and validation", arXiv:1505.02030 (2015), version 2, Section 2 (model (2.3) and Hill stimulus (2.4)), Proposition 2.1, <https://doi.org/10.48550/arXiv.1505.02030>.
