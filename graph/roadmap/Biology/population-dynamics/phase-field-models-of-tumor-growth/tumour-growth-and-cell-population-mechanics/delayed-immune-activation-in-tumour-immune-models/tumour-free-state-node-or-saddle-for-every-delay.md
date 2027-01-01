# Tumour-free state: node or saddle for every delay

This page concerns the tumour-free steady state of a delay model of tumour–immune interaction, in which immune stimulation responds to the tumour size a fixed time earlier. It asks how the local type of this state depends on the native immunity, and whether the activation delay can change that type.

**Model.** Let $x(t)$ be the non-dimensional level of immune effector cells and $y(t)$ the tumour size. Effector cells have background (native) supply $\omega>0$, turnover rate normalized to $1$ on the time scale $d>0$, stimulation strength $\rho>0$, and anti-immune (tumour-mediated inactivation) strength $\psi\ge0$. The stimulation responds to the tumour size a time $\tau\ge0$ earlier, the time needed to mount an immune response:

$$\frac{dx}{dt}=d\big(\omega-x(t)+\rho f(y(t-\tau))\,x(t)-\psi\,x(t)y(t)\big),\qquad \frac{dy}{dt}=y(t)\big(1-x(t)\big).$$

The stimulus $f$ satisfies the source's assumptions (A1)–(A5): $f$ is non-negative and Lipschitz on $[0,\infty)$; $f\le1$; $f(0)=0$, $\lim_{y\to\infty}f(y)=1$ and $f(1)=\tfrac12$; $f$ is increasing; and $f$ is differentiable. As throughout the source, $\omega+\rho>1$. Initial data are nonnegative continuous functions on $[-\tau,0]$.

Because $f(0)=0$, the constant pair $A=(\omega,0)$ is a steady state with no tumour, the tumour-free (semi-trivial) steady state. Its type refers to the roots of the characteristic equation of the system linearized at $A$. A locally stable node has two negative real roots, and a saddle has real roots of opposite signs.

**Theorem.** The tumour-free steady state $A=(\omega,0)$ is a locally stable node if $\omega>1$ and a saddle if $\omega<1$, for every $\tau\ge0$.

## Depends on

None.

## Proof depends on

- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Sources

- M. J. Piotrowska, "An immune system–tumour interactions model with discrete time delay: model analysis and validation", arXiv:1505.02030 (2015), version 2, Section 2 (assumptions (A1)–(A5)), Section 3 (system (3.1)–(3.2)), Section 3.1, Theorem 3.2, <https://doi.org/10.48550/arXiv.1505.02030>.
