# Magnasco theorem: an asymmetric periodic potential with zero-mean temporally correlated forcing produces net Brownian transport

An overdamped Brownian particle in an asymmetric periodic potential, driven by a slowly varying force of zero mean, acquires a nonzero average velocity, although at thermal equilibrium the current vanishes.

Let $x(t)$ obey $\gamma x'=-V'(x)+F(t)+\sqrt{2\gamma k_BT}\,\xi(t)$ with $\gamma,T>0$, Gaussian white noise $\xi$, a smooth $L$-periodic potential $V$, and a force $F(t)$ switching slowly between $+F_0$ and $-F_0$ with equal dwell times. For constant force $F$, let $J(F)$ be the stationary probability current of the tilted potential $V(x)-Fx$, given by the Stratonovich formula.

**Theorem (Magnasco, 1993).** Under the hypotheses above, in the adiabatic limit of slow switching the mean velocity is $L$ times the average current below; it vanishes if $V$ is symmetric ($V(x_0-x)=V(x_0+x)$ for some $x_0$) and is in general nonzero for asymmetric $V$; in the subthreshold regime $F_0<\min\{\max V',\ \max(-V')\}$, where neither constant force sustains deterministic motion, it also vanishes as $T\to0$, and for every $F_0$ it vanishes as $T\to\infty$:

$$
\langle x'\rangle=\frac{L}{2}\bigl(J(F_0)+J(-F_0)\bigr),\qquad J(0)=0 .
$$

The vanishing of $J(0)$ expresses the absence of directed transport at equilibrium; rectification arises from the asymmetry of $J(F)$ in $F$ when $V$ lacks reflection symmetry.

## Depends on

None.

## Proof depends on

- [Stratonovich steady velocity in a tilted periodic potential](../../../../Biology/biophysics/brownian-ratchets-and-molecular-motors/stratonovich-steady-velocity-in-tilted-periodic-potential.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Overdamped Langevin dynamics in a ratchet potential.
2. Stationary current in a tilted periodic potential (Stratonovich formula) and zero current at equilibrium.
3. Adiabatic averaging over slow square-wave forcing.
4. Symmetry argument and asymptotics in temperature; nonzero current for asymmetric potentials.

## Sources

- [M. O. Magnasco, *Forced thermal ratchets*, Physical Review Letters 71(10) (1993), 1477-1481.](https://doi.org/10.1103/PhysRevLett.71.1477)
