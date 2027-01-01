# AK endogenous growth technology

An AK technology makes output proportional to a broad stock of reproducible capital, so the marginal product of capital never falls below a positive constant; this is the minimal departure from neoclassical growth that sustains growth without exogenous technical progress.

**Setting.** Time is continuous or discrete. Let $K_t\ge0$ be a broad aggregate of reproducible capital (physical and human), let $A>0$ be a productivity constant and let $\delta_k\in[0,1]$ be the depreciation rate.

**Definition (AK technology).** Output is

$$
Y_t=AK_t,
$$

and capital accumulates as $\dot K_t=Y_t-C_t-\delta_kK_t$ in continuous time, or $K_{t+1}=(1-\delta_k)K_t+Y_t-C_t$ in discrete time, with $C_t\ge0$. More generally, a concave production function $F(K,L)$, increasing in $K$, is asymptotically AK if

$$
\lim_{K\to\infty}\frac{\partial F}{\partial K}(K,L)=b>0
$$

for every fixed $L>0$, so the Inada condition at infinity fails.

**Conventions.** With preferences $\int_0^\infty e^{-\rho t}\frac{C_t^{1-\sigma}-1}{1-\sigma}\,dt$, $\rho>0$, $\sigma>0$ (read as $\log C_t$ at $\sigma=1$), the continuous-time AK economy with $K_0>0$ grows at the constant rate $g=(A-\delta_k-\rho)/\sigma$ whenever $A-\delta_k>\rho$ and $\rho>(1-\sigma)g$, the latter ensuring finite utility.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Rebelo, Long-run policy analysis and long-run growth, Journal of Political Economy 99 (1991)](https://doi.org/10.1086/261764)
- [Jones and Manuelli, A convex model of equilibrium growth (1990)](https://doi.org/10.3386/w3241)
