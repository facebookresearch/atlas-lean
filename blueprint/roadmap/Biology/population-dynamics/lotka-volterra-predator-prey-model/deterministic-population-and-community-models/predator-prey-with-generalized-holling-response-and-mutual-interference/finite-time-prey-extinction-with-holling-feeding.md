# Finite-time prey extinction with Holling feeding

This page concerns a predator-prey model with logistic prey growth, a generalized Holling functional response with feeding exponent $m_1$, and mutual interference among predators. It asks whether the prey density can reach zero at a finite time when both populations start positive.

**Model.** Let $x_1$ be prey and $x_2$ predator densities, with positive constants $a_1, b_1$ (prey growth and self-limitation), $a_2$ (predator death), $w_0, w_1$ (predation and conversion), $d$ (half-saturation), a feeding exponent $0 < m_1 \le 1$ and a mutual-interference exponent $0 < m_2 \le 1$:

$$\dot x_1 = a_1 x_1 - b_1 x_1^2 - w_0 \Bigl(\frac{x_1}{x_1 + d}\Bigr)^{m_1} x_2^{m_2}, \qquad \dot x_2 = -a_2 x_2 + w_1 \Bigl(\frac{x_1}{x_1 + d}\Bigr)^{m_1} x_2^{m_2}.$$

Solutions with positive initial data stay nonnegative and are bounded.

**Theorem.** Let $0 < m_1 < 1$. There are positive initial data for which $x_1$ reaches $0$ at a finite time. Specifically, if $x_1(0)$ is small enough that $\bigl(x_1(0)\bigr)^{1-m_1}\bigl(x_1(0) + d\bigr)^{m_1} \le w_0/a_1$ and $x_2(0)$ is large enough, then $x_1(t) \to 0$ as $t \to T^{**} < \infty$, where $T^{**}$ is a finite time.

## Expansion

At $m_1 = 1$ the prey equation reads $\dot x_1 = x_1[a_1 - b_1x_1 - w_0x_2^{m_2}/(x_1+d)]$. Its bracket is bounded below along bounded solutions, so $x_1$ stays positive and the theorem fails. The condition on $x_1(0)$ is the comparison inequality $a_1 u_0 (1 + d u_0)^{m_1} \le w_0 u_0^2$ for $u_0 = 1/x_1(0)$. The final display of the proof in the source writes $a_0$ for $a_1$.

With $u = 1/x_1$ the prey equation becomes

$$\dot u = -a_1 u + b_1 + w_0 \frac{u^2}{(1 + d u)^{m_1}} x_2^{m_2},$$

so finite-time extinction of $x_1$ is finite-time blow-up of $u$. Since $\dot x_2 \ge -a_2 x_2$, the predator stays above $x_2(0) e^{-a_2 t}$, and if $x_2(0)$ is large this keeps $x_2^{m_2} \ge 1$ on the relevant time interval. The comparison equation $\dot{\tilde u} = -a_1 \tilde u + w_0 \tilde u^2 (1 + d\tilde u)^{-m_1}$ has superlinear growth of order $\tilde u^{2 - m_1}$, with $2 - m_1 > 1$, so it blows up in finite time once the quadratic term dominates at the initial value. The displayed condition on $x_1(0)$ expresses that domination. Finite-time extinction is possible only because the vector field is not Lipschitz at $x_1 = 0$ when $m_1 < 1$: the classical uniqueness argument that keeps the prey-free axis from being reached in finite time does not apply.

## Sources

- K. Antwi-Fordjour, R. D. Parshad, M. A. Beauregard, "Dynamics of a predator-prey model with generalized Holling type functional response and mutual interference" (2020), Section 4 (Theorem 4.1), <https://doi.org/10.48550/arXiv.2003.02712>.
