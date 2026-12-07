# Global stability of the disease-free SEIR state

This page concerns the reaction–diffusion SEIR epidemic model with a distributed incubation delay and a general nonlinear incidence. It asks for which values of the basic reproduction number $R_0$ all solutions approach the infection-free state.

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

The disease-free equilibrium is the constant state $(S_0, 0, 0)$ of the $(S,E,I)$ system.

**Theorem.** The disease-free equilibrium $(S_0, 0, 0)$ is globally asymptotically stable if and only if $R_0 \le 1$.

## Proof sketch

Integrate over $\Omega$ a Volterra-type Lyapunov functional. Diffusion contributes only non-positive terms via Green's formula and the Neumann condition. $(H_1)$–$(H_2)$ make the remaining reaction terms non-positive. LaSalle's invariance principle finishes the proof.

## Sources

- Abdesslem Lamrani Alaoui, Moulay Rchid Sidi Ammi, Mouhcine Tilioua and Delfim F.M. Torres, "Global stability of a diffusive SEIR epidemic model with distributed delay", in *Mathematical Analysis of Infectious Diseases*, Elsevier, 2022, 191–209, <https://doi.org/10.1016/b978-0-32-390504-6.00016-4>. Preprint version: arXiv:2202.02143 (2022), Section 3.3, Theorem 3.2, <https://doi.org/10.48550/arXiv.2202.02143>.
