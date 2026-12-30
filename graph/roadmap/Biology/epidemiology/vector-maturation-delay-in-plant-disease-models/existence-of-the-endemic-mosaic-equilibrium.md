# Existence of the endemic mosaic equilibrium

This page concerns a delay model of a whitefly-borne mosaic disease of plants, in which vectors become mature after a fixed maturation delay. It asks for which parameter values the model has an endemic equilibrium, at which healthy and infected plants and susceptible and infected vectors are all present.

**Model.** Let $x, y$ be healthy and infected plants, and $v_2, v_3$ susceptible and infected mature vectors (whiteflies). Healthy plants grow logistically with rate $r$ and capacity $k$; plants are removed at rate $\mu$, infected plants additionally at rate $\alpha$. Vectors mature after a fixed delay $\tau$, surviving maturation with probability $e^{-c\tau}$ ($c$ is the vector death rate), and recruitment is Ricker-like with carrying capacity proportional to plant density. Transmission is frequency dependent:

$$\begin{aligned}
\dot x &= r x\Big(1 - \frac{x+y}{k}\Big) - \frac{\lambda x v_3}{x+y} - \mu x, \qquad \dot y = \frac{\lambda x v_3}{x+y} - (\mu + \alpha) y,\\
\dot v_2 &= b\,V(t-\tau)\exp\!\Big(-\frac{V(t-\tau)}{a P(t-\tau)}\Big)e^{-c\tau} - \frac{\beta v_2 y}{x+y} - c v_2, \qquad \dot v_3 = \frac{\beta v_2 y}{x+y} - c v_3,
\end{aligned}$$

with $V = v_2 + v_3$, $P = x + y$, and nonnegative history on $[-\tau, 0]$. Here $b$ is the vector recruitment (birth) rate, $aP$ is the vector carrying capacity, $\lambda$ is the rate of transmission from infected vectors to healthy plants, and $\beta$ is the rate of transmission from infected plants to susceptible vectors.

Write $\bar b = b e^{-c\tau}$, and let $r > \mu$ and $\bar b > c$. The disease-free state is $\bar x = k(r - \mu)/r$, $\bar v_2 = a\bar x \ln(\bar b/c)$, and

$$\mathcal{R}_0 = \frac{\beta\lambda\,\bar v_2}{c\,\bar x\,(\alpha + \mu)} = \frac{\beta\lambda\,a\,\ln(\bar b/c)}{c\,(\alpha + \mu)} = \frac{\beta\lambda a\,\big(\ln(b/c) - c\tau\big)}{c(\alpha + \mu)} .$$

An endemic equilibrium is an equilibrium $E^* = (x^*, y^*, v_2^*, v_3^*)$ of the model with infected plants and infected vectors present. It is biologically feasible when all four of its components are positive.

**Theorem.** A biologically feasible endemic equilibrium exists if and only if

$$1 < \mathcal{R}_0 < 1 + \frac{(\beta + c)(r - \mu)}{c\,(\alpha + \mu)}.$$

## Remarks

The source's claims beyond the statement above. Solutions are nonnegative, and $\limsup_{t\to\infty}(x+y) \le M$ and $\limsup_{t\to\infty}(v_2+v_3) \le N$, where $M = \max\{rk/(4\mu),\ x(0)+y(0)\}$ and $N = \max\{abMe^{-c\tau-1}/c,\ v_2(0)+v_3(0)\}$; the region $\{x + y \le M,\ v_2 + v_3 \le N\}$ is positively invariant and attractive (model (3)–(4) with its invariant region). The source interprets the upper bound in this existence condition as the point beyond which infection can drive the plants, and with them the vectors, to extinction; this is a heuristic remark, not a proved result (section "Equilibria and Their Stability").

## Sources

- F. Al Basir, Y. N. Kyrychko, K. B. Blyuss, S. Ray, "Effects of vector maturation time on the dynamics of cassava mosaic disease", Bulletin of Mathematical Biology (2021), model (3)–(4) with invariant region, equilibria (5)–(6), existence condition (7)–(9) in section "Equilibria and Their Stability", <https://doi.org/10.1007/s11538-021-00921-4>, PMCID PMC8238769.
