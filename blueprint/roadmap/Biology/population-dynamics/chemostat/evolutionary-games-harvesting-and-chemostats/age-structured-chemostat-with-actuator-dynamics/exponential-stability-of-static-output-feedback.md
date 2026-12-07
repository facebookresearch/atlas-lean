# Exponential stability of static output feedback

This page concerns a microbial population in a bioreactor, structured by age, whose dilution rate is driven through an actuator integrator. It asks how the closed loop behaves, from every positive initial density and every initial dilution, under a static output feedback law that uses only the measured output and the dilution state, with no model of the sensor.

**Model.** Let $f(a,t) > 0$ be the age density of a microbial population in a bioreactor, ages $a \in [0,A]$, with continuous mortality $\mu \ge 0$ and fecundity $k \ge 0$ on $[0,A]$, and let the dilution rate $D(t)$ be driven through an actuator integrator with input $u(t)$:

$$
\begin{aligned}
&\partial_t f(a,t) + \partial_a f(a,t) = -\big(\mu(a) + D(t)\big) f(a,t), \qquad f(0,t) = \int_0^A k(a) f(a,t)\, da,\\
&\dot D(t) = u(t), \qquad y(t) = \int_0^A p(a) f(a,t)\, da,
\end{aligned}
$$

with $p \ge 0$ continuously differentiable and $\int_0^A p > 0$ (the measured output). The state space is $\mathcal{F} \times \mathbb{R}$, where $\mathcal{F}$ is the set of positive piecewise-$C^1$ densities satisfying the renewal condition. Assume the Lotka–Sharpe viability condition: there is $D^* > 0$ with

$$
1 = \int_0^A k(a) \exp\left(-D^* a - \int_0^a \mu(s)\, ds\right) da .
$$

Then every $f^*(a) = M \exp\left(-D^* a - \int_0^a \mu\right)$, $M > 0$, gives an equilibrium $(f^*, D^*)$. Fix one, with output setpoint $y^* = \int_0^A p f^* > 0$. We write $f[t]$ for the profile $a \mapsto f(a,t)$ at time $t$, and $\mathcal{K}_\infty$ for the class of continuous, strictly increasing functions $\alpha : [0,\infty) \to [0,\infty)$ with $\alpha(0) = 0$ and $\alpha(s) \to \infty$ as $s \to \infty$. The distance to the equilibrium is measured by

$$
R_1(f,D) = \max_{a \in [0,A]} \left| \ln \frac{f(a)}{f^*(a)} \right| + |D - D^*| .
$$

**Technical condition.** Let $\tilde k(a) = k(a) f^*(a)/f^*(0)$. The technical condition asks that there is $\lambda > 0$ with $\int_0^A |\tilde k(a) - r\lambda \int_a^A \tilde k(s)\, ds|\, da < 1$, where $r^{-1} = \int_0^A a\tilde k(a)\, da$. Let $\sigma > 0$ be small enough that the same inequality holds with the extra factor $e^{\sigma a}$ in the integrand.

**Full-state law.** With gains $k_1, k_2 > 0$ and $\tilde p = p' - p\mu$, the backstepping law

$$
u = -k_1 D - \frac{k_1}{y}\left[p(A) f(A,t) - p(0) f(0,t) - \int_0^A \tilde p(a) f(a,t)\, da\right] - k_2\left(D - D^* - k_1 \ln \frac{y}{y^*}\right)
$$

needs $f(0,t)$, $f(A,t)$ and $\tilde p$. For this law, [Exponential stability of full-state backstepping](exponential-stability-of-full-state-backstepping.md) gives a global estimate of the form below with a function $\alpha_1 \in \mathcal{K}_\infty$.

**Theorem.** Suppose $\tilde k$ satisfies the technical condition. Dropping from the backstepping law the term that needs $f(0,t)$, $f(A,t)$ and $\tilde p$ gives the implementable law $u = -(k_1 + k_2)(D - D^*) + k_1 k_2 \ln(y/y^*)$, which, under the same assumption and for every $k_1, k_2 > 0$, yields the same global estimate with some $\alpha_2 \in \mathcal{K}_\infty$ in place of $\alpha_1$ and decay rate $\sigma_1 = \min(k_1/2, k_2/2, \sigma)$: for every initial condition $(f_0, D_0) \in \mathcal{F} \times \mathbb{R}$ the closed-loop solution exists for all $t \ge 0$ and

$$
R_1\big(f[t], D(t)\big) \le e^{-\sigma_1 t / 2}\, \alpha_2\big(R_1(f_0, D_0)\big).
$$

## Expansion

The change of variables $\eta = \ln \Pi(f)$ (a projection of $f$ on the adjoint eigenfunction of the renewal operator) and $\psi(t-a) = f(a,t)/(f^*(a)\Pi(f[t])) - 1$ splits the plant into the ODE $\dot\eta = D^* - D$ and an autonomous integral delay equation $\psi(t) = \int_0^A \tilde k(a)\psi(t-a)\, da$, whose solutions decay exponentially in a suitable functional $G$ under the technical assumption on $\tilde k$.

## Sources

- Paul‐Erik Haacker, Iasson Karafyllis, Miroslav Krstić, Mamadou Diagne, "Stabilization of age‐structured chemostat hyperbolic PDE with actuator dynamics", International Journal of Robust and Nonlinear Control 34 (2024), 6741–6763, <https://doi.org/10.1002/rnc.7181>. Published version of arXiv:2306.14078, cited next; locators there refer to the arXiv version.
- Paul-Erik Haacker, Iasson Karafyllis, Miroslav Krstić, Mamadou Diagne, "Stabilization of Age-Structured Chemostat Hyperbolic PDE with Actuator Dynamics," arXiv 2023. Section 5, Theorem "Lyapunov stability of static output feedback backstepping controller with unrestricted dilution". <https://doi.org/10.48550/arXiv.2306.14078>
