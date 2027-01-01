# Rebelo core-capital endogenous growth

If a core of capital goods is reproduced with constant returns from reproducible inputs alone, the economy grows endogenously at a constant rate set by technology and preferences, and a permanent tax on capital income permanently lowers that rate.

**Setting.** Consider an AK economy in continuous time in which the core capital good is produced from capital alone, $Y=AK$ with $A>0$, depreciation $\delta_k\ge0$, and preferences $\int_0^\infty e^{-\rho t}\frac{C^{1-\sigma}-1}{1-\sigma}\,dt$ with $\rho>0$, $\sigma>0$ (for $\sigma=1$ the integrand is $e^{-\rho t}\ln C$) and initial capital $K_0>0$. Capital income is taxed at a constant rate $\tau\in[0,1)$, with no depreciation allowance, and revenue is rebated lump sum, so the after-tax return is $r_\tau=(1-\tau)A-\delta_k$. Assume $r_\tau>\rho$ and $\rho>(1-\sigma)g_0$, where $g_0\ge g_\tau$ is the rate below for $\tau=0$. Then utility is finite and consumption positive both on the taxed and on the untaxed path. (The condition with $g_\tau$ alone would not be enough for the comparison with $\tau=0$: for $A=4$, $\delta_k=0$, $\rho=1$, $\sigma=\tfrac12$ and $\tau=\tfrac58$ it holds, but $g_0=6$ exceeds the output-capital ratio.)

**Theorem (Rebelo 1991).** The competitive equilibrium is a balanced growth path from the initial date, with $C$, $K$ and $Y$ all growing at

$$
g_\tau=\frac{(1-\tau)A-\delta_k-\rho}{\sigma}.
$$

The rate $g_\tau$ is strictly increasing in $A$, strictly decreasing in $\rho$ and in $\tau$; a permanent rise in $\tau$ permanently lowers growth, and the untaxed equilibrium $\tau=0$ coincides with the planner's optimum.

## Depends on

- [AK endogenous growth technology](ak-endogenous-growth-technology.md)

## Proof depends on

None.

## Sources

- [Rebelo, Long-run policy analysis and long-run growth, Journal of Political Economy 99 (1991)](https://doi.org/10.1086/261764)
