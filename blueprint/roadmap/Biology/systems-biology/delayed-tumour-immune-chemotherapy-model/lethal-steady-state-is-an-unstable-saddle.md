# Lethal steady state is an unstable saddle

This page concerns the delayed tumour-immune-normal cell model without drug. It asks about the local stability of the lethal steady state, where both tumour cells and normal cells have died off and only effector cells remain.

**Model.** Let $E(t)$ be activated effector immune cells, $T(t)$ tumour cells and $N(t)$ normal cells, with a recruitment delay $\tau\ge 0$ and no drug ($u\equiv 0$):

$$
\begin{aligned}
E'(t)&=\sigma+\frac{\rho E(t-\tau)T(t-\tau)}{\eta+T(t-\tau)}-\mu E(t-\tau)T(t-\tau)-\delta E(t),\\
T'(t)&=r_2T(t)\bigl(1-\beta T(t)\bigr)-nE(t)T(t)-c_1N(t)T(t),\\
N'(t)&=r_3N(t)\bigl(1-\beta_2N(t)\bigr)-c_2T(t)N(t),
\end{aligned}
$$

with all parameters positive, continuous nonnegative initial functions on $[-\tau,0]$, and normalization $\beta_2=1$.

Here $\sigma$ is the constant influx rate of effector cells, $\rho$ is the maximum immune response rate, and $\eta$ is the steepness of the immune response. $\mu$ is the rate at which interaction with tumour cells inactivates effector cells, and $\delta$ is the death rate of effector cells. $r_2$ and $r_3$ are the growth rates of tumour and normal cells, and $\beta$ and $\beta_2$ are their reciprocal carrying capacities. $n$ is the rate at which effector cells kill tumour cells, and $c_1$ and $c_2$ are the competition coefficients between normal and tumour cells. The delay $\tau$ is the time the immune system needs to develop a response after it recognizes tumour cells.

The lethal state is the steady state $(\sigma/\delta,0,0)$, in which the normal and tumour cell populations have died off. Its eigenvalues are those of the Jacobian of the system linearized at that state.

**Theorem.** The lethal state $(\sigma/\delta,0,0)$ has eigenvalues $-\delta$, $r_2-n\sigma/\delta$ and $r_3>0$, so it is always an unstable saddle.

## Sources

- Rihan FA, Abdelrahman DH, Al-Maskari F, Ibrahim F, Abdeen MA. Delay differential model for tumour-immune response with chemoimmunotherapy and optimal control. *Computational and Mathematical Methods in Medicine* (2014) 982978. <https://doi.org/10.1155/2014/982978>. PMCID: PMC4147205. Section 3.2.
