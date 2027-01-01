# R0 threshold for the disease-free mosaic state

This page concerns a delay model of a whitefly-borne mosaic disease of plants, in which vectors become mature after a fixed maturation delay. It asks how the stability of the disease-free equilibrium, with only healthy plants and uninfected vectors, depends on the basic reproduction number.

**Model.** Let $x, y$ be healthy and infected plants, and $v_2, v_3$ susceptible and infected mature vectors (whiteflies). Healthy plants grow logistically with rate $r$ and capacity $k$; plants are removed at rate $\mu$, infected plants additionally at rate $\alpha$. Vectors mature after a fixed delay $\tau$, surviving maturation with probability $e^{-c\tau}$ ($c$ is the vector death rate), and recruitment is Ricker-like with carrying capacity proportional to plant density. Transmission is frequency dependent:

$$\begin{aligned}
\dot x &= r x\Big(1 - \frac{x+y}{k}\Big) - \frac{\lambda x v_3}{x+y} - \mu x, \qquad \dot y = \frac{\lambda x v_3}{x+y} - (\mu + \alpha) y,\\
\dot v_2 &= b\,V(t-\tau)\exp\!\Big(-\frac{V(t-\tau)}{a P(t-\tau)}\Big)e^{-c\tau} - \frac{\beta v_2 y}{x+y} - c v_2, \qquad \dot v_3 = \frac{\beta v_2 y}{x+y} - c v_3,
\end{aligned}$$

with $V = v_2 + v_3$, $P = x + y$, and nonnegative history on $[-\tau, 0]$. Here $b$ is the vector recruitment (birth) rate, $aP$ is the vector carrying capacity, $\lambda$ is the rate of transmission from infected vectors to healthy plants, and $\beta$ is the rate of transmission from infected plants to susceptible vectors.

Write $\bar b = b e^{-c\tau}$. For $r > \mu$ and $\bar b > c$ the disease-free state is $\bar x = k(r - \mu)/r$, $\bar v_2 = a\bar x \ln(\bar b/c)$, that is, the equilibrium $(x, y, v_2, v_3) = (\bar x, 0, \bar v_2, 0)$, and

$$\mathcal{R}_0 = \frac{\beta\lambda\,\bar v_2}{c\,\bar x\,(\alpha + \mu)} = \frac{\beta\lambda\,a\,\ln(\bar b/c)}{c\,(\alpha + \mu)} = \frac{\beta\lambda a\,\big(\ln(b/c) - c\tau\big)}{c(\alpha + \mu)} .$$

Linearizing the model at the disease-free equilibrium gives a characteristic equation for the exponents $\xi$ of solutions $e^{\xi t}$. One factor of it, the vector-only factor, comes from the total vector population $V$ with the plants held at $\bar x$:

$$\xi + c - c\big(1 - \ln(\bar b/c)\big)e^{-\xi\tau} = 0 .$$

**Theorem.** Let $r > \mu$ and $\bar b > c$, and assume in addition $\ln(\bar b/c) \le 2$ (that is, $c < \bar b \le c e^2$), so that the vector-only factor of the characteristic equation is stable for every delay. Then the disease-free equilibrium is stable for $\mathcal{R}_0 < 1$, unstable for $\mathcal{R}_0 > 1$, and undergoes a steady-state bifurcation at $\mathcal{R}_0 = 1$.

## Expansion

At the disease-free state the vector population settles where Ricker recruitment balances death, $\ln(\bar b/c) = \bar v_2/(a\bar x)$, so the vector-to-plant ratio is $a\ln(\bar b/c)$; $\mathcal{R}_0$ is the product of infections of plants by one infected vector, $\lambda/c$, and of vectors by one infected plant, $\beta/(\alpha+\mu)$ scaled by the vector-to-plant ratio. Because $\ln(\bar b/c) = \ln(b/c) - c\tau$, longer maturation lowers $\mathcal{R}_0$ linearly, and the disease is eliminated for $\tau > \big(\ln(b/c) - c(\alpha+\mu)/(\beta\lambda a)\big)/c$, while vectors themselves persist only for $\tau < \ln(b/c)/c$.

The hypothesis $\ln(\bar b/c) \le 2$ is needed. At $\xi = i\omega$ with real $\omega$, the real part of the vector-only factor vanishes when $-c+c(1-\ln(\bar b/c))\cos(\omega\tau)=0$. The source claims that this equation "can never be satisfied" and states stability for $\mathcal{R}_0<1$ without the hypothesis, but the equation has solutions when $\ln(\bar b/c)>2$.

## Sources

- F. Al Basir, Y. N. Kyrychko, K. B. Blyuss, S. Ray, "Effects of vector maturation time on the dynamics of cassava mosaic disease", Bulletin of Mathematical Biology (2021), model (3)–(4), equilibria (5)–(6), characteristic equation (10)–(11), Theorem 1, <https://doi.org/10.1007/s11538-021-00921-4>, PMCID PMC8238769.
