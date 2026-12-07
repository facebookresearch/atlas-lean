# Dengue infection dies out when R0 is below one

This page concerns an age-structured dengue model in which mosquitoes pass through an early-life stage. It asks what happens to the infection in vectors and hosts when the basic reproductive number $\mathcal{R}_0$ is below one and the vector population settles at a positive state.

**Model.** Mosquitoes pass through an early-life (egg/larva) stage $E(t)$ and are susceptible $S_v$ or infected $I_v$, with $N_v = S_v + I_v$. Eggs are laid at the Kolmogorov-type rate $f(N_v) = N_v\, g(N_v)$, where $g \ge 0$ is differentiable, $g(0) > 0$ and $g(\infty) = 0$; eggs die at rate $\mu_e$ and mature at rate $\delta$; adults die at rate $\mu_v$, and $\beta_v$ is the host-to-vector transmission rate. Hosts are structured by age $a$ with mortality $\mu_h(a)$, age-specific vector-to-host transmission $\beta(a)$ and recovery $\gamma(a)$. New hosts enter at age $0$ at the constant rate $\Lambda$, all susceptible, and $n(t,a)$ is the host age density. With host proportions $s_h, i_h, r_h$ (susceptible, infected, recovered) of the age density $n(t,a)$, so that $s_h(t,0) = 1$ and $i_h(t,0) = r_h(t,0) = 0$,

$$\frac{dE}{dt} = f(N_v) - (\delta + \mu_e)E, \qquad \frac{dS_v}{dt} = \delta E - \beta_v B(t) S_v - \mu_v S_v, \qquad \frac{dI_v}{dt} = \beta_v B(t) S_v - \mu_v I_v,$$

$$(\partial_t + \partial_a) s_h = -\beta(a) s_h \frac{I_v}{N_v}, \qquad (\partial_t + \partial_a) i_h = \beta(a) s_h \frac{I_v}{N_v} - \gamma(a) i_h, \qquad (\partial_t + \partial_a) r_h = \gamma(a) i_h,$$

where $B(t) = \int_0^\infty p(t,a)\, i_h(t,a)\, da$ is the force of infection on vectors under proportional mixing, $p(t,a) = c(a) n(t,a)/\int_0^\infty c\, n\, da$ with activity rate $c(a)$, and $p_\infty(a) = c(a) n^*(a)/\int_0^\infty c\, n^*\, da$ is its limit at the stationary host age distribution $n^*(a) = \Lambda e^{-\int_0^a \mu_h}$. The functions $\beta$, $\gamma$, $\mu_h$ and $c$ are continuous, $\beta$ is bounded, $c$ is positive and bounded, and $\int_0^\infty \mu_h = \infty$, so that every host dies at a finite age. Set

$$\phi = \frac{(\delta + \mu_e)\mu_v}{\delta}.$$

**Vector states.** The pair $(E, N_v)$ satisfies the autonomous subsystem $dE/dt = f(N_v) - (\delta + \mu_e)E$, $dN_v/dt = \delta E - \mu_v N_v$. Its positive vector states are its steady states with $N_v^* > 0$. They are the solutions of $g(N_v^*) = \phi$, each giving $(E^*, N_v^*) = (\mu_v N_v^*/\delta, N_v^*)$.

**Basic reproductive number.** Define

$$\mathcal{R}_0 = \frac{\beta_v}{\mu_v}\int_0^\infty\!\!\int_0^a p_\infty(a)\, \beta(\tau)\, e^{-\int_\tau^a \gamma(h)\,dh}\, d\tau\, da,$$

which for constant parameters $\beta$, $\gamma$, $\mu_h$ reduces to $\mathcal{R}_0 = \beta_v\beta/\big(\mu_v(\mu_h + \gamma)\big)$.

**Theorem.** Consider a solution with $N_v(t) > 0$ for all $t \ge 0$ whose vector part $(E(t), N_v(t))$ converges to a positive vector state $(E^*, N_v^*)$ as $t \to \infty$. If $\mathcal{R}_0 < 1$, the infection dies out: $I_v(t)\to0$ and $i_h(t,a)\to0$ as $t\to\infty$.

## Expansion

For the infection, $\mathcal{R}_0 = G(0)$, where $G(\psi) = \frac{\beta_v}{\psi+\mu_v}\int_0^\infty\!\int_0^a p_\infty(a)\,\beta(\tau)\,e^{-\int_\tau^a(\psi+\gamma(h))\,dh}\,d\tau\,da$ and $G(\psi) = 1$ is the characteristic equation of the infected subsystem: a host infected at age $\tau$ stays infectious to age $a$ with probability $e^{-\int_\tau^a \gamma}$, contributes to vector infection with weight $p_\infty(a)$, and an infected vector lives $1/\mu_v$ on average.

Proof sketch. Let $x = I_v/N_v \in [0,1]$. Then $x' = \beta_v B S_v/N_v - \mu_v x - x N_v'/N_v$, and the last term tends to $0$ because $N_v \to N_v^* > 0$ and $N_v' = \delta E - \mu_v N_v \to 0$. Along characteristics, $s_h \le 1$ gives $i_h(t,a) \le \int_0^a \beta(\tau) e^{-\int_\tau^a \gamma}\, x(t-a+\tau)\, d\tau$ for $a < t$. The hosts older than $t$ carry a share of $p(t,\cdot)$ that tends to $0$, because every host dies. So $\limsup B \le (\mu_v/\beta_v)\,\mathcal{R}_0 \limsup x$, and the $x$ equation gives $\limsup x \le (\beta_v/\mu_v)\limsup B \le \mathcal{R}_0 \limsup x$. Hence $x \to 0$ when $\mathcal{R}_0 < 1$, so $I_v \to 0$, $B \to 0$ and $i_h(t,a) \to 0$.

*Note.* The source states this theorem as global asymptotic stability of the disease-free solution, but its proof shows only that steady states with $\mathcal{R}_0 < 1$ are disease-free. Global stability of one disease-free equilibrium also fails when several stable vector states coexist. A non-monotone $g$ allows this, and the source gives a numerical case with four locally stable positive vector states. The $(E,N_v)$ subsystem is autonomous, so no single disease-free equilibrium attracts all solutions. The theorem above therefore keeps the conclusion that the infection dies out, as in the source's numerical example with $\mathcal{R}_0 < 1$ and several vector states, and it assumes that the vector part converges to a positive vector state. In that form it strengthens the source's steady-state argument to a statement about solutions.

## Sources

- F. Sanchez and J. G. Calvo, "Dengue model with early-life stage of vectors and age-structure within host", arXiv:1908.02434 (2019), Theorem 3.4 (Section 3.2), <https://doi.org/10.48550/arXiv.1908.02434>.
