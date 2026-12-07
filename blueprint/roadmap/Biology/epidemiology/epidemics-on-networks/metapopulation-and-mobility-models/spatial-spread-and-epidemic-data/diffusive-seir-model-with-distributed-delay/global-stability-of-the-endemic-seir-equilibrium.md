# Global stability of the endemic SEIR equilibrium

This page concerns the long-time behaviour of the reaction–diffusion SEIR epidemic model with a distributed incubation delay and a general nonlinear incidence. It asks which state the solutions that carry infection approach when the basic reproduction number $R_0$ exceeds one.

**Model.** On a bounded smooth domain $\Omega \subset \mathbb R^n$ with homogeneous Neumann boundary conditions,

$$\begin{aligned}
\partial_t S - k_S\Delta S &= b - \mu S - \beta\int_0^h g(\tau)\,f\big(S(x,t), I(x,t-\tau)\big)\,d\tau,\\
\partial_t E - k_E\Delta E &= \beta\int_0^h g(\tau)\,f\big(S(x,t), I(x,t-\tau)\big)\,d\tau - (\mu + \alpha)E,\\
\partial_t I - k_I\Delta I &= \alpha E - (\mu + c + \gamma)I,
\end{aligned}$$

and $\partial_t R - k_R\Delta R = \gamma I - \mu R$ (decoupled). Here $b$ is recruitment, $\mu$ natural death, $\beta$ the transmission coefficient, $\alpha$ the rate of becoming infectious, $c$ disease death, $\gamma$ recovery, $k_\bullet > 0$ diffusion coefficients and $g \ge 0$ a delay kernel on $[0,h]$ with $\int_0^h g = 1$, where $h$ is the maximum time taken to become infectious. The incidence $f : \mathbb R_+^2 \to \mathbb R_+$ is continuously differentiable in the interior of $\mathbb R_+^2$, satisfies $f(0,I) = f(S,0) = 0$ for $S, I \ge 0$, and
- $(H_1)$ $f$ is strictly increasing in $S \ge 0$ for fixed $I > 0$ and increasing in $I > 0$ for fixed $S \ge 0$;
- $(H_2)$ $\phi(S,I) = f(S,I)/I$ is bounded and decreasing in $I > 0$ for fixed $S \ge 0$, and $k(S) = \lim_{I\to0^+}\phi(S,I)$ is a continuous increasing function of $S \ge 0$.

This covers bilinear, saturated and Beddington–DeAngelis-type incidences. Solutions start from continuous non-negative initial histories, that is, elements of $C([-h,0],\mathbb X)$. This is the space of continuous maps from $[-h,0]$ to the space $\mathbb X$ of continuous functions on $\bar\Omega$ with values in $\mathbb R_+^4$, with the sup-norm.

Let $S_0 = b/\mu$ and

$$R_0 = \frac{\beta\alpha\,k(S_0)}{(\mu+\alpha)(\mu+\gamma+c)}, \qquad k(S_0) = \partial_I f(S_0, 0).$$

The spatially homogeneous endemic equilibrium $(S^*, E^*, I^*)$ is a constant solution of the $(S,E,I)$ system with $E^*, I^* > 0$. It satisfies $b = \mu S^* + \beta f(S^*,I^*)$, $\beta f(S^*,I^*) = (\mu+\alpha)E^*$ and $\alpha E^* = (\mu+c+\gamma)I^*$.

**Theorem.** Let $R_0 > 1$ and let $(S^*, E^*, I^*)$ be the spatially homogeneous endemic equilibrium. Then it is globally asymptotically stable for initial histories carrying infection, that is, those whose solution does not have $E = I = 0$ on $\Omega$ for all $t \ge 0$.

The restriction is needed. A solution with $E = I = 0$ for all $t \ge 0$ (for instance one whose initial $E$ and $I$ vanish identically) stays infection-free and converges to the disease-free equilibrium $(S_0, 0, 0)$. Theorem 3.3 of the source states global stability without this restriction and so has this gap.

## Proof sketch

Integrate over $\Omega$ a Volterra-type Lyapunov functional. A solution carrying infection has $E, I > 0$ on $\bar\Omega$ from some time on (strong maximum principle), so the endemic functional is defined from then on. Use a functional of the form

$$\int_\Omega\Big[S - S^* - \int_{S^*}^S\frac{f(S^*,I^*)}{f(\sigma,I^*)}d\sigma + E - E^* - E^*\ln\frac{E}{E^*} + \frac{\mu+\alpha}{\alpha}\Big(I - I^* - I^*\ln\frac{I}{I^*}\Big) + \text{delay terms}\Big]dx,$$

where the delay terms are $\beta f(S^*,I^*)\int_0^h g(\tau)\int_{t-\tau}^t \Phi\big(f(S^*,I(s))/f(S^*,I^*)\big)\,ds\,d\tau$ with $\Phi(u) = u - 1 - \ln u$. Diffusion contributes only non-positive terms such as $-k_S S^*\int_\Omega |\nabla S|^2/S^2$ via Green's formula and the Neumann condition. $(H_1)$–$(H_2)$ make the remaining reaction terms non-positive. LaSalle's invariance principle finishes the proof.

## Sources

- Abdesslem Lamrani Alaoui, Moulay Rchid Sidi Ammi, Mouhcine Tilioua and Delfim F.M. Torres, "Global stability of a diffusive SEIR epidemic model with distributed delay", in *Mathematical Analysis of Infectious Diseases*, Elsevier, 2022, 191–209, <https://doi.org/10.1016/b978-0-32-390504-6.00016-4>. Preprint version: arXiv:2202.02143 (2022), Section 3.4, Theorem 3.3, <https://doi.org/10.48550/arXiv.2202.02143>.
