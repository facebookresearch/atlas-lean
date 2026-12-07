# Boundedness of diffusive SEIR solutions

This page concerns a reaction–diffusion SEIR epidemic model with a distributed incubation delay and a general nonlinear incidence on a bounded domain. It asks whether the total population carried by a solution can grow without limit over time.

**Model.** On a bounded smooth domain $\Omega \subset \mathbb R^n$ with homogeneous Neumann boundary conditions,

$$\begin{aligned}
\partial_t S - k_S\Delta S &= b - \mu S - \beta\int_0^h g(\tau)\,f\big(S(x,t), I(x,t-\tau)\big)\,d\tau,\\
\partial_t E - k_E\Delta E &= \beta\int_0^h g(\tau)\,f\big(S(x,t), I(x,t-\tau)\big)\,d\tau - (\mu + \alpha)E,\\
\partial_t I - k_I\Delta I &= \alpha E - (\mu + c + \gamma)I,
\end{aligned}$$

and $\partial_t R - k_R\Delta R = \gamma I - \mu R$ (decoupled). Here $b$ is recruitment, $\mu$ natural death, $\beta$ the transmission coefficient, $\alpha$ the rate of becoming infectious, $c$ disease death, $\gamma$ recovery, $k_\bullet > 0$ diffusion coefficients and $g \ge 0$ a delay kernel on $[0,h]$ with $\int_0^h g = 1$, where $h$ is the maximum time taken to become infectious. The incidence $f : \mathbb R_+^2 \to \mathbb R_+$ is continuously differentiable in the interior of $\mathbb R_+^2$ and satisfies $f(0,I) = f(S,0) = 0$ for $S, I \ge 0$. Solutions start from continuous non-negative initial histories $(S,E,I,R)(x,\theta)$, $\theta \in [-h,0]$, $x \in \bar\Omega$.

Along a solution, the total population at time $t$ is

$$N(t) = \int_\Omega \big(S(x,t) + E(x,t) + I(x,t) + R(x,t)\big)\,dx,$$

so $N(0)$ is the total population at $t = 0$. $|\Omega|$ is the volume of $\Omega$.

**Theorem.** For the system above, its solutions are bounded: along each solution, $N(t) \le \max\{b|\Omega|/\mu,\ N(0)\}$ for every $t \ge 0$ at which the solution is defined.

## Proof sketch

Add the four equations and integrate over $\Omega$. Green's formula and the Neumann condition remove the diffusion terms, and dropping $-cI \le 0$ gives $N'(t) \le b|\Omega| - \mu N(t)$. So $0 \le N(t) \le b|\Omega|/\mu + N(0)e^{-\mu t}$, which gives the bound.

## Sources

- Abdesslem Lamrani Alaoui, Moulay Rchid Sidi Ammi, Mouhcine Tilioua and Delfim F.M. Torres, "Global stability of a diffusive SEIR epidemic model with distributed delay", in *Mathematical Analysis of Infectious Diseases*, Elsevier, 2022, 191–209, <https://doi.org/10.1016/b978-0-32-390504-6.00016-4>. Preprint version: arXiv:2202.02143 (2022), Section 3.1, Proposition 3.2, <https://doi.org/10.48550/arXiv.2202.02143>.
