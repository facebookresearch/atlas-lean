# Only equilibria of diffusive SEIR when R0 > 1

This page concerns all the time-independent states of the reaction–diffusion SEIR epidemic model with a distributed incubation delay and a general nonlinear incidence, including states that depend on position. It asks which such states exist when the basic reproduction number $R_0$ exceeds one.

**Model.** On a bounded smooth domain $\Omega \subset \mathbb R^n$ with homogeneous Neumann boundary conditions,

$$\begin{aligned}
\partial_t S - k_S\Delta S &= b - \mu S - \beta\int_0^h g(\tau)\,f\big(S(x,t), I(x,t-\tau)\big)\,d\tau,\\
\partial_t E - k_E\Delta E &= \beta\int_0^h g(\tau)\,f\big(S(x,t), I(x,t-\tau)\big)\,d\tau - (\mu + \alpha)E,\\
\partial_t I - k_I\Delta I &= \alpha E - (\mu + c + \gamma)I,
\end{aligned}$$

and $\partial_t R - k_R\Delta R = \gamma I - \mu R$ (decoupled). Here $b$ is recruitment, $\mu$ natural death, $\beta$ the transmission coefficient, $\alpha$ the rate of becoming infectious, $c$ disease death, $\gamma$ recovery, $k_\bullet > 0$ diffusion coefficients and $g \ge 0$ a delay kernel on $[0,h]$ with $\int_0^h g = 1$, where $h$ is the maximum time taken to become infectious. The incidence $f : \mathbb R_+^2 \to \mathbb R_+$ is continuously differentiable in the interior of $\mathbb R_+^2$, satisfies $f(0,I) = f(S,0) = 0$ for $S, I \ge 0$, and
- $(H_1)$ $f$ is strictly increasing in $S \ge 0$ for fixed $I > 0$ and increasing in $I > 0$ for fixed $S \ge 0$;
- $(H_2)$ $\phi(S,I) = f(S,I)/I$ is bounded and decreasing in $I > 0$ for fixed $S \ge 0$, and $k(S) = \lim_{I\to0^+}\phi(S,I)$ is a continuous increasing function of $S \ge 0$.

This covers bilinear, saturated and Beddington–DeAngelis-type incidences.

Let $S_0 = b/\mu$ and

$$R_0 = \frac{\beta\alpha\,k(S_0)}{(\mu+\alpha)(\mu+\gamma+c)}, \qquad k(S_0) = \partial_I f(S_0, 0).$$

An equilibrium is a non-negative solution $(S,E,I)(x)$ of the $(S,E,I)$ system with the Neumann condition that does not depend on $t$. It may depend on $x \in \bar\Omega$. The disease-free equilibrium is $(S_0, 0, 0)$. A spatially homogeneous endemic equilibrium is a constant state $(S^*, E^*, I^*)$ with $E^*, I^* > 0$ that satisfies $b = \mu S^* + \beta f(S^*,I^*)$, $\beta f(S^*,I^*) = (\mu+\alpha)E^*$ and $\alpha E^* = (\mu+c+\gamma)I^*$. By [Unique endemic SEIR equilibrium when R0 > 1](unique-endemic-seir-equilibrium-when-r0-1.md), exactly one such constant state exists when $R_0 > 1$. This page states that no other equilibrium, constant or not, exists.

**Theorem.** If $R_0 > 1$, there is a unique spatially homogeneous endemic equilibrium $(S^*, E^*, I^*)$, it is the only equilibrium besides the disease-free one: every equilibrium of the $(S,E,I)$ system, whether it depends on $x$ or not, is $(S_0, 0, 0)$ or $(S^*, E^*, I^*)$.

## Sources

- Abdesslem Lamrani Alaoui, Moulay Rchid Sidi Ammi, Mouhcine Tilioua and Delfim F.M. Torres, "Global stability of a diffusive SEIR epidemic model with distributed delay", in *Mathematical Analysis of Infectious Diseases*, Elsevier, 2022, 191–209, <https://doi.org/10.1016/b978-0-32-390504-6.00016-4>. Preprint version: arXiv:2202.02143 (2022), Section 3.4, Theorem 3.3, <https://doi.org/10.48550/arXiv.2202.02143>.
