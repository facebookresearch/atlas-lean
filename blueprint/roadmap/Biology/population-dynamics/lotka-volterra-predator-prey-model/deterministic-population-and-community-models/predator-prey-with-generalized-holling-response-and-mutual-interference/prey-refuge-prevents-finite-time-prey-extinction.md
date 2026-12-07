# Prey refuge prevents finite-time prey extinction

This page concerns the predator-prey model of [Finite-time prey extinction with Holling feeding](finite-time-prey-extinction-with-holling-feeding.md) when a refuge protects a fraction of the prey from predators. It asks whether such a refuge can stop the prey from going extinct in finite time.

**Model.** Let $x_1$ be prey and $x_2$ predator densities, with positive constants $a_1, b_1$ (prey growth and self-limitation), $a_2$ (predator death), $w_0, w_1$ (predation and conversion), $d$ (half-saturation), a feeding exponent $0 < m_1 \le 1$ and a mutual-interference exponent $0 < m_2 \le 1$. Replace $x_1$ by $r x_1$ inside the functional response of both equations, where $r \in [0,1]$ is the fraction of prey exposed to predators ($r = 1$ recovers the model without refuge, and $r = 0$ is complete protection):

$$\dot x_1 = a_1 x_1 - b_1 x_1^2 - w_0 \Bigl(\frac{r x_1}{r x_1 + d}\Bigr)^{m_1} x_2^{m_2}, \qquad \dot x_2 = -a_2 x_2 + w_1 \Bigl(\frac{r x_1}{r x_1 + d}\Bigr)^{m_1} x_2^{m_2}.$$

Solutions with positive initial data stay nonnegative and are bounded. $K_2$ is a constant that bounds the predator density $x_2(t)$ from above. The prey goes extinct in finite time if $x_1(t) \to 0$ as $t$ approaches some finite time.

**Theorem.** For any initial condition with $0 < x_1(0) < a_1/b_1$ and $x_2(0) > 0$ whose prey component goes extinct in finite time when $r = 1$, there is a threshold $r^* > 0$, depending on $x_1(0)$, the parameters and an upper bound $K_2$ for the predator, such that for every refuge level $r < r^*$ the prey does not go extinct in finite time.

## Expansion

With $u = 1/x_1$, finite-time extinction of $x_1$ is finite-time blow-up of $u$. With a refuge, the predation term in the equation for $u$ is bounded by $w_0 r^{m_1} d^{-m_1} u^{2-m_1} K_2^{m_2}$. Shrinking $r$ makes the linear decay $-a_1 u$ dominate along the trajectory, so $u$ stays bounded.

## Sources

- K. Antwi-Fordjour, R. D. Parshad, M. A. Beauregard, "Dynamics of a predator-prey model with generalized Holling type functional response and mutual interference" (2020), Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.2003.02712>.
