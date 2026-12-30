# Delay-induced Hopf bifurcation of endemic state

This page concerns a delay model of a whitefly-borne mosaic disease of plants, in which vectors become mature after a fixed maturation delay. It asks how the stability of the endemic equilibrium changes as the maturation delay grows, and when this delay makes the equilibrium lose stability.

**Model.** Let $x, y$ be healthy and infected plants, and $v_2, v_3$ susceptible and infected mature vectors (whiteflies). Healthy plants grow logistically with rate $r$ and capacity $k$; plants are removed at rate $\mu$, infected plants additionally at rate $\alpha$. Vectors mature after a fixed delay $\tau$, surviving maturation with probability $e^{-c\tau}$ ($c$ is the vector death rate), and recruitment is Ricker-like with carrying capacity proportional to plant density. Transmission is frequency dependent:

$$\begin{aligned}
\dot x &= r x\Big(1 - \frac{x+y}{k}\Big) - \frac{\lambda x v_3}{x+y} - \mu x, \qquad \dot y = \frac{\lambda x v_3}{x+y} - (\mu + \alpha) y,\\
\dot v_2 &= b\,V(t-\tau)\exp\!\Big(-\frac{V(t-\tau)}{a P(t-\tau)}\Big)e^{-c\tau} - \frac{\beta v_2 y}{x+y} - c v_2, \qquad \dot v_3 = \frac{\beta v_2 y}{x+y} - c v_3,
\end{aligned}$$

with $V = v_2 + v_3$, $P = x + y$, and nonnegative history on $[-\tau, 0]$. Here $b$ is the vector recruitment (birth) rate, $aP$ is the vector carrying capacity, $\lambda$ is the rate of transmission from infected vectors to healthy plants, and $\beta$ is the rate of transmission from infected plants to susceptible vectors.

Write $\bar b = b e^{-c\tau}$, and let $r > \mu$ and $\bar b > c$. The disease-free state is $\bar x = k(r - \mu)/r$, $\bar v_2 = a\bar x \ln(\bar b/c)$, and the basic reproduction number, as a function of the delay, is

$$\mathcal{R}_0(\tau) = \frac{\beta\lambda\,\bar v_2}{c\,\bar x\,(\alpha + \mu)} = \frac{\beta\lambda\,a\,\ln(\bar b/c)}{c\,(\alpha + \mu)} = \frac{\beta\lambda a\,\big(\ln(b/c) - c\tau\big)}{c(\alpha + \mu)} .$$

The endemic equilibrium is the equilibrium $E^* = (x^*, y^*, v_2^*, v_3^*)$ of the model whose four components are all positive. Linearizing the model at $E^*$ gives a transcendental characteristic equation for the exponents $\xi$ of solutions $e^{\xi t}$,

$$\xi^4 + \sigma_1\xi^3 + \sigma_2\xi^2 + \sigma_3\xi + \sigma_4 + e^{-\tau\xi}\big(\eta_1\xi^3 + \eta_2\xi^2 + \eta_3\xi + \eta_4\big) = 0,$$

where the real coefficients $\sigma_i$ and $\eta_i$ are computed from the partial derivatives of the model's right-hand side at $E^*$; the $\eta_i$ come from the delayed recruitment term. The coefficients depend on $\tau$ through $\bar b = b e^{-c\tau}$. At $\tau = 0$ the equation is the quartic $\xi^4 + A_1\xi^3 + A_2\xi^2 + A_3\xi + A_4 = 0$ with $A_i = \sigma_i + \eta_i$. Its Routh–Hurwitz conditions are $A_1 > 0$, $A_4 > 0$, $A_1A_2 - A_3 > 0$ and $(A_1A_2 - A_3)A_3 - A_1^2A_4 > 0$.

The frequency polynomial is the quartic in $z = \omega^2$

$$H(z) = z^4 + \gamma_1 z^3 + \gamma_2 z^2 + \gamma_3 z + \gamma_4,$$

with $\gamma_1 = \sigma_1^2 - 2\sigma_2 - \eta_1^2$, $\gamma_2 = 2\sigma_4 + \sigma_2^2 - 2\sigma_1\sigma_3 - \eta_2^2 + 2\eta_1\eta_3$, $\gamma_3 = -2\sigma_4\sigma_2 + \sigma_3^2 + 2\eta_2\eta_4 - \eta_3^2$ and $\gamma_4 = \sigma_4^2 - \eta_4^2$, so that $H(\omega^2) = |P(i\omega)|^2 - |Q(i\omega)|^2$ for the polynomials $P(\xi) = \xi^4 + \sigma_1\xi^3 + \sigma_2\xi^2 + \sigma_3\xi + \sigma_4$ and $Q(\xi) = \eta_1\xi^3 + \eta_2\xi^2 + \eta_3\xi + \eta_4$ of the characteristic equation. The source prints $\gamma_1$ and $\gamma_2$ without the terms in $\eta_1$ (Section 3, Eqs. (17)–(18) and the coefficients defined after (18)); the coefficients here follow from the characteristic equation above. $H'$ is the derivative of $H$. For a positive root $z_0$ of $H$, a corresponding critical delay is a delay $\tau > 0$ at which $\xi = i\sqrt{z_0}$ solves the characteristic equation.

**Theorem.** Fix the parameters other than $\tau$ and consider the delays $\tau$ for which the endemic equilibrium exists, $1 < \mathcal{R}_0(\tau) < 1 + (\beta + c)(r - \mu)/(c(\alpha + \mu))$; since $\mathcal{R}_0(\tau)$ decreases linearly in $\tau$, these delays form an interval. Suppose the endemic equilibrium is stable at $\tau = 0$ (Routh–Hurwitz conditions on the $\tau = 0$ characteristic quartic). If, for every such $\tau$, the frequency polynomial $H(z)$ has no positive real root, then the endemic equilibrium is locally asymptotically stable for all such $\tau$. If $H$ has a positive real root $z_0$ with $H'(z_0) \ne 0$ and $\tau_0$ is the smallest corresponding critical delay, then the endemic equilibrium is locally asymptotically stable for $\tau \in [0, \tau_0)$, unstable for $\tau > \tau_0$ (within the existence interval), and undergoes a Hopf bifurcation at $\tau = \tau_0$, from which periodic oscillations can emerge.

## Remarks

The source's claims beyond the statement above. Numerical continuation shows that the maturation delay can both stabilize and destabilize the endemic state (Remark 1 and section "Numerical Stability Analysis and Simulations").

## Sources

- F. Al Basir, Y. N. Kyrychko, K. B. Blyuss, S. Ray, "Effects of vector maturation time on the dynamics of cassava mosaic disease", Bulletin of Mathematical Biology (2021), model (3)–(4), equilibria (5)–(6), existence condition (7)–(9), characteristic equation (10)–(11), frequency polynomial (17)–(18), Theorem 3, Remark 1, section "Numerical Stability Analysis and Simulations", <https://doi.org/10.1007/s11538-021-00921-4>, PMCID PMC8238769.
