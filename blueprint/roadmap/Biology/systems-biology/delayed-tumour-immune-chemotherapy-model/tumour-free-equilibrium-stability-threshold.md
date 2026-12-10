# Tumour-free equilibrium stability threshold

This page concerns the delayed tumour-immune-normal cell model without drug. It asks when the tumour-free steady state, where tumour cells are absent and normal cells are at their carrying capacity, is locally asymptotically stable, and whether the recruitment delay changes this.

**Model.** Let $E(t)$ be activated effector immune cells, $T(t)$ tumour cells and $N(t)$ normal cells, with a recruitment delay $\tau\ge 0$ and no drug ($u\equiv 0$):

$$
\begin{aligned}
E'(t)&=\sigma+\frac{\rho E(t-\tau)T(t-\tau)}{\eta+T(t-\tau)}-\mu E(t-\tau)T(t-\tau)-\delta E(t),\\
T'(t)&=r_2T(t)\bigl(1-\beta T(t)\bigr)-nE(t)T(t)-c_1N(t)T(t),\\
N'(t)&=r_3N(t)\bigl(1-\beta_2N(t)\bigr)-c_2T(t)N(t),
\end{aligned}
$$

with all parameters positive, continuous nonnegative initial functions on $[-\tau,0]$, and normalization $\beta_2=1$.

Here $\sigma$ is the constant influx rate of effector cells, $\rho$ is the maximum immune response rate, and $\eta$ is the steepness of the immune response. $\mu$ is the rate at which interaction with tumour cells inactivates effector cells, and $\delta$ is the death rate of effector cells. $r_2$ and $r_3$ are the growth rates of tumour and normal cells, and $\beta$ and $\beta_2$ are their reciprocal carrying capacities. $n$ is the rate at which effector cells kill tumour cells, and $c_1$ and $c_2$ are the competition coefficients between normal and tumour cells. The delay $\tau$ is the time the immune system needs to develop a response after it recognizes tumour cells. The eigenvalues $\lambda_1,\lambda_2,\lambda_3$ are those of the Jacobian of the system linearized at the steady state.

**Theorem.** The tumour-free steady state is $E_0=(\sigma/\delta,\,0,\,1)$. Its linearization has eigenvalues $\lambda_1=-\delta$, $\lambda_2=r_2-n\sigma/\delta-c_1$ and $\lambda_3=-r_3$, independently of $\tau$ (the delayed terms enter only through an entry that does not affect the triangular spectrum). Hence $E_0$ is locally asymptotically stable for every delay $\tau\ge 0$ if $r_2<n\sigma/\delta+c_1$.

Only this sufficient direction is claimed.

## Expansion

At $E_0$ the factor $T$ multiplies every delayed term, so the characteristic matrix is upper triangular apart from $e^{-\lambda\tau}$ factors in the $(E,T)$ entry, and the delay cannot move the eigenvalues. The quantity $n\sigma/\delta$ is the per-capita kill exerted by the tumour-free immune equilibrium $\sigma/\delta$; the condition says immune kill plus competition from normal tissue must exceed intrinsic tumour growth. If the condition fails, this criterion no longer guarantees a stable tumour-free state, which motivates the optimal control formulation of the companion article.

## Sources

- Rihan FA, Abdelrahman DH, Al-Maskari F, Ibrahim F, Abdeen MA. Delay differential model for tumour-immune response with chemoimmunotherapy and optimal control. *Computational and Mathematical Methods in Medicine* (2014) 982978. <https://doi.org/10.1155/2014/982978>. PMCID: PMC4147205. Section 3.1, Eqs. (12)-(13).
