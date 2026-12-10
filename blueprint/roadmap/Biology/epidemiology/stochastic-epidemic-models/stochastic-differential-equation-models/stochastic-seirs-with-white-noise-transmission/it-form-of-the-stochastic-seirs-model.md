# Itô form of the stochastic SEIRS model

This page is about the stochastic SEIRS model with vital rates, in which white noise perturbs the transmission rate and the model is read as a Stratonovich system. It answers two questions. Which Itô system does the same solution satisfy? What is the quadratic variation of the exposed fraction?

**Model.** Let $S, E, I, R$ be population fractions with $S + E + I + R = 1$, birth and death rate $\delta > 0$, latency rate $\alpha > 0$, recovery rate $\nu > 0$ and loss-of-immunity rate $\gamma > 0$. The transmission rate is $\beta(t) = \beta_0(t)\,(1 + \sigma \zeta(t))$ with $\beta_0$ positive, bounded and continuous, noise intensity $\sigma > 0$, and $\zeta\,dt = dW_t$ for a standard Wiener process $W$. Interpreted in the Stratonovich sense ($\circ$), the model is

$$\begin{aligned}
dS &= (\delta - \beta_0 S I + \gamma R - \delta S)\,dt - \sigma \beta_0 S I \circ dW_t, \\
dE &= (\beta_0 S I - (\alpha + \delta) E)\,dt + \sigma \beta_0 S I \circ dW_t, \\
dI &= (\alpha E - (\nu + \delta) I)\,dt, \qquad dR = (\nu I - (\gamma + \delta) R)\,dt .
\end{aligned}$$

It has a unique global solution that stays in $[0,1]^4$ when started there.

**Notation.** Write the state as $x = (x_1, x_2, x_3, x_4) = (S, E, I, R)$ and the Stratonovich system above as $dx_i = \bar f_i\,dt + g_i \circ dW_t$. So $\bar f_i$ is the $dt$ coefficient of the $i$-th equation, and $g = (g_1, g_2, g_3, g_4) = (-\sigma\beta_0 S I,\ \sigma\beta_0 S I,\ 0,\ 0)$ is its diffusion vector. An Itô system with the same diffusion vector is written $dx_i = f_i\,dt + g_i\,dW_t$, and $f_i$ is its drift. For a process $X$, $\langle X \rangle_t$ is its quadratic variation, and $d\langle X \rangle_t$ is the increment of that quadratic variation.

**Proposition (Itô form).** By the Stratonovich-to-Itô drift correction $f_i = \bar f_i + \tfrac12 \sum_k g_k\, \partial g_i / \partial x_k$, the same solution satisfies the Itô system

$$\begin{aligned}
dS &= \big(\delta - \beta_0 S I + \gamma R - \delta S + \tfrac12 \sigma^2 \beta_0^2 S I^2\big)\,dt - \sigma \beta_0 S I\, dW_t, \\
dE &= \big(\beta_0 S I - (\alpha + \delta) E - \tfrac12 \sigma^2 \beta_0^2 S I^2\big)\,dt + \sigma \beta_0 S I\, dW_t,
\end{aligned}$$

with the $I$ and $R$ equations unchanged, and the quadratic variation of $E$ is $d\langle E \rangle_t = \sigma^2 \beta_0^2 S^2 I^2\, dt$.

## Depends on

- [Solution of the closed SEIR system for times t ≥ 0](../../../sir-seir-and-sis-models/seir-epidemic-model/is-solution.md)

## Proof depends on

None.

## Expansion

Only the $S$ and $E$ equations carry noise, with diffusion vector $g = (-h, h, 0, 0)$ where $h = \sigma\beta_0 S I$. Since $g_I = 0$, the drift correction involves only $\partial h/\partial S = \sigma\beta_0 I$: it equals $\tfrac12(-h)(-\sigma\beta_0 I) = \tfrac12\sigma^2\beta_0^2 S I^2$ for $S$ and $\tfrac12(-h)(\sigma\beta_0 I) = -\tfrac12\sigma^2\beta_0^2 S I^2$ for $E$.

## Sources

- A. Mummert and O. M. Otunuga, "Parameter identification for a stochastic SEIRS epidemic model: case study influenza", Journal of Mathematical Biology 79 (2019), 705–729, Sect. 3.1, Theorem 1, Eq. (7) and the quadratic variation of $E$ stated before Eq. (8), <https://doi.org/10.1007/s00285-019-01374-z> (PMCID: PMC7080032).
