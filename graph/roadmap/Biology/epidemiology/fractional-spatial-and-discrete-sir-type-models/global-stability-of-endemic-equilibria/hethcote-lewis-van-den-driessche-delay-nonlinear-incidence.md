# Hethcote–Lewis–van den Driessche SIRS model with delay and nonlinear incidence

An SIRS model with a fixed period of temporary immunity and nonlinear incidence $\beta I^pS$ can lose stability of its endemic equilibrium through a Hopf bifurcation as the immunity period grows, while the disease-free equilibrium is globally stable below threshold.

Let fractions $S,I,R\ge 0$, $S+I+R=1$, satisfy an SIRS model with birth and death rate $\mu>0$, recovery rate $\gamma>0$, incidence $\beta I^pS$ with $\beta>0$ and $p>0$, and a fixed immune period $\omega>0$ after which surviving recovered individuals return to $S$:

**Theorem (Hethcote, Lewis and van den Driessche, 1989).** Under the hypotheses above, with dynamics

$$
\dot I(t)=\beta I(t)^pS(t)-(\gamma+\mu)I(t),\qquad R(t)=\int_{t-\omega}^{t}\gamma I(u)e^{-\mu(t-u)}\,du ,
$$

the disease-free equilibrium is globally asymptotically stable when $p=1$ and $\beta\le\gamma+\mu$; and there are parameter values with $p\ge 1$ for which, as $\omega$ increases through a critical value $\omega_c$, a pair of roots of the delay characteristic equation at the endemic equilibrium crosses the imaginary axis transversally, giving a Hopf bifurcation to periodic solutions.

## Depends on

None.

## Proof depends on

- [Supercritical and subcritical planar Hopf bifurcation](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/supercritical-and-subcritical-hopf-bifurcation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SIRS model with fixed immune period and nonlinear incidence; equilibria.
2. Characteristic equation with delay at the endemic equilibrium.
3. Crossing of the imaginary axis as $\omega$ varies and the Hopf bifurcation.

## Sources

- [H. W. Hethcote, M. A. Lewis and P. van den Driessche, *An epidemiological model with a delay and a nonlinear incidence rate*, Journal of Mathematical Biology 27 (1989), 49-64](https://doi.org/10.1007/BF00276080)
