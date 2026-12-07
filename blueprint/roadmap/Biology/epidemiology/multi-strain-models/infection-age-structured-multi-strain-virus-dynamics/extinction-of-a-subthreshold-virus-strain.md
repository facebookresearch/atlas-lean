# Extinction of a subthreshold virus strain

This page concerns a within-host model in which $n$ virus strains compete for one population of target cells, and infected cells are structured by age since infection. It asks what happens over time to a strain whose reproduction number is below one.

Consider $n$ virus strains competing within a host for target cells. Let $T(t)$ be the uninfected target-cell concentration, $V_i(t)$ the free virus of strain $i$, and $T_i^*(t,a)$ the density of cells infected by strain $i$ with age since infection $a$:

$$\frac{dT}{dt} = f(T) - \sum_{i=1}^n k_i V_i T, \qquad \frac{dV_i}{dt} = \int_0^\infty p_i(a)\,T_i^*(t,a)\,da - \gamma_i V_i,$$

$$\partial_t T_i^* + \partial_a T_i^* = -\delta_i(a)\,T_i^*, \qquad T_i^*(t,0) = k_i V_i(t)\,T(t).$$

Here $f$ is the net growth rate of uninfected cells. The numbers $k_i$ and $\gamma_i$ are the infection rate and the clearance rate of strain $i$. The functions $p_i(a)$ and $\delta_i(a)$ are the per-capita virion-production rate and death rate of strain-$i$ infected cells of age $a$. Assume $f$ is smooth and that, for some $\overline T_0 > 0$, $f(T) > 0$ on $[0,\overline T_0)$ and $f(T) < 0$ for $T > \overline T_0$ (e.g. $f(T) = s - cT$ or $s - cT + rT(1 - T/T_{\max})$). So $\overline T_0$ is the target-cell level of an uninfected host. Assume also $p_i, \delta_i \in L^\infty_+$, $p_i \le \kappa$ and $\delta_i \ge b > 0$ a.e. The state space is $X = \mathbb R_+^{n+1} \times (L^1_+(0,\infty))^n$. With survival $\phi_i(a) = \exp(-\int_0^a \delta_i)$ and burst size $N_i = \int_0^\infty p_i\phi_i\,da$, the **strain reproduction number** is

$$\mathcal R_i = \frac{N_i k_i \overline T_0}{\gamma_i}.$$

**Proposition.** If $\mathcal R_i < 1$, then $V_i(t) \to 0$ and $\int_0^\infty T_i^*(t,a)\,da \to 0$ as $t \to \infty$.

## Sources

- Cameron J. Browne, "A Multi-Strain Virus Model with Infected Cell Age Structure: Application to HIV", arXiv (2013). Section 4.2, Proposition 4.1. <https://doi.org/10.48550/arXiv.1309.0237>. Published version: Nonlinear Analysis: Real World Applications 22 (2015), 354–372, <https://doi.org/10.1016/j.nonrwa.2014.10.004>; locators above refer to the arXiv version.
