# Asset pricing with stochastic differential utility

In a diffusion economy with a representative agent having recursive stochastic differential utility, the equilibrium discount factor depends on both consumption and the utility process, and expected excess returns are linear in covariances with consumption growth and with the market return.

**Setting.** Uncertainty is a Brownian filtration on $[0,T]$. Utility $V$ of a consumption process $c>0$ solves

$$
V_t=E_t\Big[\int_t^Tf(c_s,V_s)\,ds\Big],
$$

for a normalized aggregator $f$ that is continuously differentiable with $f_c>0$ and Lipschitz in $V$. Assume the Duffie–Epstein consumption and aggregator integrability conditions, including square integrability of the integral of $|f(C_s,0)|$, and regularity and integrability permitting the utility-gradient calculation. State the nonlogarithmic Kreps–Porteus specialization for $\gamma\ne1$, treating logarithmic limits separately. Aggregate consumption $C$ and asset prices are Ito processes and the representative agent consumes $C$ in equilibrium.

**Theorem (Duffie and Epstein 1992).** The equilibrium state-price density, a [stochastic discount factor](stochastic-discount-factor.md) in continuous time, is

$$
\xi_t=\exp\Big(\int_0^tf_V(C_s,V_s)\,ds\Big)f_c(C_t,V_t).
$$

For the Kreps-Porteus aggregator with relative risk aversion $\gamma>0$ and elasticity of intertemporal substitution $1/\vartheta$, $\vartheta>0$, $\vartheta\ne1$, set $\theta=(1-\gamma)/(1-\vartheta)$. Then every asset $i$ with instantaneous expected return $\mu_i$ satisfies

$$
\mu_i-r=\theta\vartheta\,\frac{\operatorname{Cov}_t(dP_i/P_i,\,dC/C)}{dt}+(1-\theta)\,\frac{\operatorname{Cov}_t(dP_i/P_i,\,dW/W)}{dt},
$$

where $W$ is the value of the claim to aggregate consumption; $\theta=1$ recovers the consumption CAPM and $\vartheta\to0$ with fixed $\gamma$ moves weight to the market.

## Expansion

- Establish existence and uniqueness of $V$ by a backward stochastic differential equation argument using the Lipschitz property of $f$.
- Compute the utility gradient: a perturbation of consumption changes $V_0$ by $E[\int_0^T\xi_t\,\delta c_t\,dt]$ with $\xi$ as stated, so $\xi$ is the state-price density in equilibrium.
- For the Kreps-Porteus aggregator, homotheticity expresses $V$ through wealth and consumption; Ito's formula for $\log\xi$ gives the two-covariance pricing formula.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Proof depends on

- [Breeden consumption CAPM](breeden-consumption-capm.md)
- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Duffie and Epstein, Asset pricing with stochastic differential utility (1992)](https://doi.org/10.1093/rfs/5.3.411)
