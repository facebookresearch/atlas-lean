# Endemic dengue steady state when R0 exceeds one

This page concerns an age-structured dengue model in which mosquitoes pass through an early-life stage. It asks whether the infection can persist at a steady state when the vectors can survive and the basic reproductive number $\mathcal{R}_0$ exceeds one.

**Model.** Mosquitoes pass through an early-life (egg/larva) stage $E(t)$ and are susceptible $S_v$ or infected $I_v$, with $N_v = S_v + I_v$. Eggs are laid at the Kolmogorov-type rate $f(N_v) = N_v\, g(N_v)$, where $g \ge 0$ is differentiable with derivative $g'$, $g(0) > 0$ and $g(\infty) = 0$; eggs die at rate $\mu_e$ and mature at rate $\delta$; adults die at rate $\mu_v$, and $\beta_v$ is the host-to-vector transmission rate. Hosts are structured by age $a$ with mortality $\mu_h(a)$, age-specific vector-to-host transmission $\beta(a)$ and recovery $\gamma(a)$. New hosts enter at age $0$ at the constant rate $\Lambda$, and $n(t,a)$ is the host age density. With host proportions $s_h, i_h, r_h$ (susceptible, infected, recovered) of the age density $n(t,a)$,

$$\frac{dE}{dt} = f(N_v) - (\delta + \mu_e)E, \qquad \frac{dS_v}{dt} = \delta E - \beta_v B(t) S_v - \mu_v S_v, \qquad \frac{dI_v}{dt} = \beta_v B(t) S_v - \mu_v I_v,$$

$$(\partial_t + \partial_a) s_h = -\beta(a) s_h \frac{I_v}{N_v}, \qquad (\partial_t + \partial_a) i_h = \beta(a) s_h \frac{I_v}{N_v} - \gamma(a) i_h, \qquad (\partial_t + \partial_a) r_h = \gamma(a) i_h,$$

where $B(t) = \int_0^\infty p(t,a)\, i_h(t,a)\, da$ is the force of infection on vectors under proportional mixing, $p(t,a) = c(a) n(t,a)/\int_0^\infty c\, n\, da$ with activity rate $c(a)$, and $p_\infty(a) = c(a) n^*(a)/\int_0^\infty c\, n^*\, da$ is its limit at the stationary host age distribution $n^*(a) = \Lambda e^{-\int_0^a \mu_h}$. Set

$$\phi = \frac{(\delta + \mu_e)\mu_v}{\delta}.$$

**Vector states and steady states.** A vector state is a number $N^* > 0$ with $g(N^*) = \phi$. It gives the positive steady state $(E^*, N_v^*) = (\mu_v N^*/\delta, N^*)$ of the subsystem $dE/dt = f(N_v) - (\delta + \mu_e)E$, $dN_v/dt = \delta E - \mu_v N_v$. An endemic steady state is a steady state of the model with $I_v^* > 0$ and $i_h^*(a)$ not identically zero. It is age-nonuniform when its host proportions $s_h^*(a)$, $i_h^*(a)$, $r_h^*(a)$ vary with the age $a$.

**Basic reproductive number.** Define

$$\mathcal{R}_0 = \frac{\beta_v}{\mu_v}\int_0^\infty\!\!\int_0^a p_\infty(a)\, \beta(\tau)\, e^{-\int_\tau^a \gamma(h)\,dh}\, d\tau\, da,$$

which for constant parameters $\beta$, $\gamma$, $\mu_h$ reduces to $\mathcal{R}_0 = \beta_v\beta/\big(\mu_v(\mu_h + \gamma)\big)$.

**Theorem.** If some vector state $N^*$ with $g(N^*) = \phi$ and $g'(N^*) < 0$ exists and $\mathcal{R}_0 > 1$, there is an endemic, age-nonuniform stable steady state.

## Expansion

In $\mathcal{R}_0$, a host infected at age $\tau$ stays infectious to age $a$ with probability $e^{-\int_\tau^a \gamma}$, contributes to vector infection with weight $p_\infty(a)$, and an infected vector lives $1/\mu_v$ on average. The vector demographic threshold and the epidemiological threshold thus separate.

## Sources

- F. Sanchez and J. G. Calvo, "Dengue model with early-life stage of vectors and age-structure within host", arXiv:1908.02434 (2019), Theorem 3.5 (Section 3.2), <https://doi.org/10.48550/arXiv.1908.02434>.
