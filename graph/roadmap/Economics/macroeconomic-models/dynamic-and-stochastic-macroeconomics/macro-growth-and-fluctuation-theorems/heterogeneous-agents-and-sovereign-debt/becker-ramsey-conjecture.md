# Becker proof of the Ramsey conjecture

In a neoclassical growth economy with heterogeneous discount factors and no borrowing, the stationary equilibrium gives all capital to the most patient household, whose discount factor pins the interest rate, while every other household consumes only its wage income.

**Setting.** Households $h=1,\dots,H$ have utilities $\sum_{t\ge0}\beta_h^tu_h(c_{ht})$ with $1>\beta_1>\beta_h>0$ for $h\ge2$, and $u_h$ strictly increasing, strictly concave, $C^1$, with $u_h'(0^+)=\infty$. Household $h$ supplies $\ell_h>0$ units of labor inelastically and owns capital $k_{ht}\ge0$ (no borrowing). Technology is a neoclassical production function of aggregate capital $K$ and labor $L=\sum_h\ell_h$, with depreciation rate $\delta\in[0,1]$; factor markets are competitive, with gross return $R(K)=1+F_K(K,L)-\delta$ and wage $w(K)$. See the [Ramsey-Cass-Koopmans economy](../../ramsey-cass-koopmans-growth/ramsey-cass-koopmans-economy.md) for the single-household case. Assume $\beta_1R(K)>1$ for small $K>0$ and $\beta_1R(K)<1$ for large $K$.

**Theorem (Becker 1980).** There is a unique stationary competitive equilibrium. In it, aggregate capital $K^*$ solves $\beta_1R(K^*)=1$, household $1$ holds $k_1=K^*$ and consumes $c_1=(R(K^*)-1)K^*+w(K^*)\ell_1$, and every household $h\ge2$ holds $k_h=0$ and consumes $c_h=w(K^*)\ell_h$.

## Expansion

- In a stationary equilibrium each household's Euler inequality reads $1\ge\beta_hR$ with equality if $k_h>0$; at most one discount factor can satisfy equality.
- If household $1$ held no capital, some $h\ge2$ would have $\beta_hR=1$, so $\beta_1R>1$ and household $1$ would accumulate, a contradiction; hence $\beta_1R(K^*)=1$.
- Then $\beta_hR(K^*)<1$ for $h\ge2$, so their constraints bind; uniqueness follows from strict monotonicity of $R$.

## Depends on

None.

## Proof depends on

- [Ramsey-Cass-Koopmans neoclassical optimal growth model](../../ramsey-cass-koopmans-growth/ramsey-cass-koopmans-economy.md)

## Sources

- [Becker (1980), On the Long-Run Steady State in a Simple Dynamic Model of Equilibrium with Heterogeneous Households, Quarterly Journal of Economics 95(2), 375-382](https://doi.org/10.2307/1885506)
