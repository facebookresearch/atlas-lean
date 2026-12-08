# Tumour-free state: node or saddle for every delay

This page concerns the tumour-free steady state of a delay model of tumour–immune interaction, in which immune stimulation responds to the tumour size a fixed time earlier. It asks how the local type of this state depends on the native immunity, and whether the activation delay can change that type.

**Model.** Let $x(t)$ be the non-dimensional level of immune effector cells and $y(t)$ the tumour size. Effector cells have background (native) supply $\omega>0$, turnover rate normalized to $1$ on the time scale $d>0$, stimulation strength $\rho>0$, and anti-immune (tumour-mediated inactivation) strength $\psi\ge0$. The stimulation responds to the tumour size a time $\tau\ge0$ earlier, the time needed to mount an immune response:

$$\frac{dx}{dt}=d\big(\omega-x(t)+\rho f(y(t-\tau))\,x(t)-\psi\,x(t)y(t)\big),\qquad \frac{dy}{dt}=y(t)\big(1-x(t)\big).$$

The stimulus $f$ is increasing, saturating and smooth with $f(0)=0$. Initial data are nonnegative continuous functions on $[-\tau,0]$.

Because $f(0)=0$, the constant pair $A=(\omega,0)$ is a steady state with no tumour, the tumour-free (semi-trivial) steady state. Its type refers to the roots of the characteristic equation of the system linearized at $A$. A locally stable node has two negative real roots, and a saddle has real roots of opposite signs.

**Theorem.** The tumour-free steady state $A=(\omega,0)$ is a locally stable node if $\omega>1$ and a saddle if $\omega<1$, for every $\tau\ge0$.

## Expansion

The semi-trivial state has characteristic roots $-d$ and $1-\omega$ for every $\tau$: at $y=0$ the linearized tumour equation $\dot y=(1-\omega)y$ does not involve $x$, so the linearization is triangular and the delayed term $d\rho\omega f'(0)y(t-\tau)$ of the effector equation (present when $f'(0)\ne0$, as for $\alpha=1$) does not enter the characteristic equation, which explains its delay independence.

## Depends on

None.

## Proof depends on

- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Sources

- M. J. Piotrowska, "An immune system–tumour interactions model with discrete time delay: model analysis and validation", arXiv:1505.02030 (2015). <https://doi.org/10.48550/arXiv.1505.02030> — Theorem trivialss (semi-trivial steady state $A$), Section 3.
