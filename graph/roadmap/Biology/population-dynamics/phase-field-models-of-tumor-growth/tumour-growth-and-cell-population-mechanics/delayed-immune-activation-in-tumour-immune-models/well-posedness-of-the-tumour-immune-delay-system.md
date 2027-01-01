# Well-posedness of the tumour–immune delay system

This page concerns the initial-value problem for a delay model of tumour–immune interaction, in which immune stimulation responds to the tumour size a fixed time earlier. It asks whether solutions that start from nonnegative history data exist for all time, are unique, and keep their sign.

**Model.** Let $x(t)$ be the non-dimensional level of immune effector cells and $y(t)$ the tumour size. Effector cells have background (native) supply $\omega>0$, turnover rate normalized to $1$ on the time scale $d>0$, stimulation strength $\rho>0$, and anti-immune (tumour-mediated inactivation) strength $\psi\ge0$. The stimulation responds to the tumour size a time $\tau\ge0$ earlier, the time needed to mount an immune response:

$$\frac{dx}{dt}=d\big(\omega-x(t)+\rho f(y(t-\tau))\,x(t)-\psi\,x(t)y(t)\big),\qquad \frac{dy}{dt}=y(t)\big(1-x(t)\big).$$

The stimulus $f$ satisfies the source's assumptions (A1)–(A2): $f$ is non-negative and Lipschitz on $[0,\infty)$; and $f\le1$. As throughout the source, $\omega+\rho>1$. Initial data are nonnegative continuous functions on $[-\tau,0]$.

**Theorem.** For nonnegative continuous initial data there is a unique global solution, and it stays nonnegative.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. J. Piotrowska, "An immune system–tumour interactions model with discrete time delay: model analysis and validation", arXiv:1505.02030 (2015), version 2, Section 2 (assumptions (A1)–(A2)), Section 3 (system (3.1)–(3.2)), Theorem 3.1, <https://doi.org/10.48550/arXiv.1505.02030>.
