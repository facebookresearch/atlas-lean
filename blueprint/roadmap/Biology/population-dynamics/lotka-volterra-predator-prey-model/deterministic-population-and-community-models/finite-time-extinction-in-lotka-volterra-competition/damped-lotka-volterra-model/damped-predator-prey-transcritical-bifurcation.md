# Damped predator–prey: transcritical bifurcation

This page is about how the equilibria of the "damped" Lotka–Volterra predator–prey system with positive parameters change as the combination $\gamma\delta$ passes the value $\alpha\sigma$. It also covers what this change means for the predator.

**Model.** The "damped" Lotka–Volterra predator–prey system

$$\frac{dx}{dt} = \delta - \alpha x - \beta xy, \qquad \frac{dy}{dt} = \gamma xy - \sigma y,$$

with $\alpha, \beta, \gamma, \delta, \sigma > 0$, replaces the linear prey growth term of the classical Lotka–Volterra model by a constant prey inflow $\delta$ and a linear prey loss $\alpha x$. Here $x$ is the prey and $y$ is the predator. The positive quadrant is invariant. The predator-free equilibrium is $(\delta/\alpha, 0)$. With $a = \frac{\gamma}{\sigma}\delta - \alpha$, the other equilibrium is the coexistence equilibrium $p_* = \big(\frac{\sigma}{\gamma},\ \frac{a}{\beta}\big)$. It lies in the open positive quadrant when $\gamma\delta > \alpha\sigma$.

**Theorem.** As $\gamma\delta$ decreases through $\alpha\sigma$, $p_*$ merges with the predator-free equilibrium $(\delta/\alpha, 0)$ and leaves the positive quadrant: a transcritical bifurcation to predator extinction.

## Sources

- Sergiy Koshkin and Isaiah Meyers, "Harmonic Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model", *Mathematics Magazine* 95 (2022), 172–187, <https://doi.org/10.1080/0025570x.2022.2055424>. Preprint version: arXiv:2206.09561 (2022), section "Bifurcation to predator extinction", <https://doi.org/10.48550/arXiv.2206.09561>.
