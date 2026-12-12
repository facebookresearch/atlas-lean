# Sidrauski superneutrality of money

In the infinite-horizon growth model with money in the utility function and lump-sum monetary transfers, steady-state capital and consumption do not depend on the money growth rate: capital satisfies the modified golden rule.

**Setting.** Continuous time, no population growth, depreciation $\delta\ge0$. A household maximizes $\int_0^\infty e^{-\rho t}u(c_t,m_t)\,dt$, $\rho>0$, with $u$ strictly increasing, strictly concave and $C^2$; $f$ is strictly increasing, strictly concave, $C^2$, with $f'(0^+)=\infty$ and $f'(\infty)=0$. Nominal money grows at rate $\mu$ and is distributed as lump-sum transfers $\tau_t=\mu m_t$. With inflation $\pi_t$,

$$
\dot k_t+\dot m_t=f(k_t)-\delta k_t+\tau_t-c_t-\pi_tm_t .
$$

**Theorem (Sidrauski 1967).** In any steady state with $c^*,m^*>0$: $\pi=\mu$, capital $k^*$ is the unique solution of

$$
f'(k^*)=\rho+\delta,
$$

and $c^*=f(k^*)-\delta k^*$; both are independent of $\mu$. Real balances satisfy $u_m(c^*,m^*)/u_c(c^*,m^*)=\rho+\mu$, so $m^*$ depends on $\mu$ (and is decreasing in $\mu$ when $u_{cm}\ge0$).

**Proof sketch.** The costate of wealth satisfies $\dot\lambda=\lambda\left(\rho+\delta-f'(k)\right)$, and arbitrage between money and capital gives $u_m/u_c=f'(k)-\delta+\pi$. In steady state $\dot\lambda=0$ gives $f'(k^*)=\rho+\delta$, and $\dot m=0$ gives $\pi=\mu$, so $u_m/u_c=\rho+\mu$.

## Depends on

- [Ramsey Euler equation and the modified golden rule](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/ramsey-cass-koopmans-growth/ramsey-euler-equation-and-modified-golden-rule.md)

## Proof depends on

None.

## Sources

- Miguel Sidrauski, Rational choice and patterns of growth in a monetary economy, American Economic Review 57(2), 534-544, 1967; companion article by the same author, Rational choice and patterns of growth, Journal of Political Economy 77, 575-585, 1969: [doi:10.1086/259552](https://doi.org/10.1086/259552)
