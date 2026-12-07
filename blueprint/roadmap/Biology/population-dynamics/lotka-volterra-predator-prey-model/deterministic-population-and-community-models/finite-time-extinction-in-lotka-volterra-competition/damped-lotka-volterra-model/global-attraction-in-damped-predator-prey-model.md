# Global attraction in damped predator–prey model

This page is about the long-time behaviour of the "damped" Lotka–Volterra predator–prey system with positive parameters. When the coexistence equilibrium lies in the open positive quadrant, which state do trajectories that start with both populations positive approach?

**Model.** The "damped" Lotka–Volterra predator–prey system

$$\frac{dx}{dt} = \delta - \alpha x - \beta xy, \qquad \frac{dy}{dt} = \gamma xy - \sigma y,$$

with $\alpha, \beta, \gamma, \delta, \sigma > 0$, replaces the prey growth term $ax$ ($a > 0$) of the classical Lotka–Volterra model by a constant prey inflow $\delta$ and a linear prey loss $\alpha x$. Here $x$ is the prey and $y$ is the predator. The same equations describe target cells $x$ and infected cells $y$ in basic virus dynamics, susceptibles and infectives in SIR models with demography, and nutrient–hormone interactions in plant growth. The positive quadrant is invariant. A trajectory starts at $(x_0, y_0)$ when $(x(0), y(0)) = (x_0, y_0)$.

**Theorem.** Suppose $\gamma\delta > \alpha\sigma$ (equivalently $\mathcal{R} = \frac{\gamma\delta}{\alpha\sigma} > 1$) and put $a = \frac{\gamma}{\sigma}\delta - \alpha > 0$. Then the coexistence equilibrium

$$p_* = \Big(\frac{\sigma}{\gamma},\ \frac{a}{\beta}\Big)$$

attracts every trajectory starting at $x_0, y_0 > 0$.

## Proof sketch

Split the vector field as $X = X_0 + Z$ with the undamped Lotka–Volterra part $X_0 = (ax - \beta xy,\ \gamma xy - \sigma y)$ and the remainder $Z = (\delta - (\alpha + a)x,\ 0)$. The classical Volterra function

$$V(x,y) = \gamma x - \sigma\ln x + \beta y - a\ln y$$

is a first integral of $X_0$, so along $X$,

$$\dot V = \nabla V \cdot Z = -\frac{\gamma(a+\alpha)}{x}\Big(x - \frac{\sigma}{\gamma}\Big)\Big(x - \frac{\delta}{a+\alpha}\Big) = -\frac{\gamma(a+\alpha)}{x}\Big(x - \frac{\sigma}{\gamma}\Big)^2 \le 0,$$

because the choice of $a$ makes $\frac{\delta}{a+\alpha} = \frac{\sigma}{\gamma}$. By LaSalle's principle (limit points lie where $\dot V = 0$, i.e. on $x = \sigma/\gamma$, whose only invariant subset is $p_*$) and the properness of $V$ on the open quadrant, every positive trajectory converges to $p_*$. The analogy is with a damped harmonic oscillator: $V$ plays the role of energy, conserved for $X_0$ and dissipated by $Z$, and close to $p_*$ the approach is by damped oscillations when $(\gamma\delta/\sigma)^2 < 4\sigma a$ (the Jacobian at $p_*$ has trace $-\gamma\delta/\sigma$ and determinant $\sigma a$; otherwise $p_*$ is a stable node, for example at $\alpha = \beta = \gamma = \sigma = 1$, $\delta = 1.1$).

## Sources

- Sergiy Koshkin and Isaiah Meyers, "Harmonic Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model", *Mathematics Magazine* 95 (2022), 172–187, <https://doi.org/10.1080/0025570x.2022.2055424>. Preprint version: arXiv:2206.09561 (2022), Theorem 2 (section "Global attraction"), <https://doi.org/10.48550/arXiv.2206.09561>.
