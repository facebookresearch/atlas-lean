# Growth economy with price-independent generalized linear preferences

The *growth economy with price-independent generalized linear preferences* has a unit interval of households $i \in [0, 1]$, each with $N(t) = e^{nt}$ identical members, $n \ge 0$. Each member of
household $i$ is endowed with $l_i \in (\bar l, \infty)$ units of labor, for some $\bar l > 0$, supplied inelastically, and the household starts with per-capita wealth $a_i(0) \ge 0$; aggregate labor is
$L(t) = N(t)\int_0^1l_i\,di$.

- *Preferences.* Household $i$ maximizes $\int_0^\infty e^{-(\rho-n)t}V(P_G(t), P_S(t), e_i(t))\,dt$, with $\rho > n$, where $e_i$ is per-capita expenditure and $V$ is the indirect utility of the
    [expenditure system of price-independent generalized linear preferences](expenditure-system-of-pigl-preferences.md), here with $0 \le \varepsilon \le \gamma < 1$ and $\nu > 0$ (the cases $\varepsilon = 0$ or $\gamma = 0$ read as limits). Expenditure must satisfy

    $$e_i(t)^\varepsilon \ge \frac{1-\varepsilon}{1-\gamma}\nu P_G(t)^\gamma P_S(t)^{\varepsilon-\gamma},$$

    the source's validity condition (3). The household chooses $e_i$ and $a_i$ subject to

    $$\dot a_i = (r - n)a_i + wl_i - e_i,\qquad \lim_{t\to\infty}e_i^{\varepsilon-1}P_S^{-\varepsilon}a_ie^{-(\rho-n)t} = 0,$$

    and splits $e_i = P_Gx^i_G + P_Sx^i_S$ between goods and services to maximize instantaneous utility.

- *Technology.* Capital satisfies $\dot K = X_I - \delta K$ with $\delta \ge 0$, where $X_I$ is gross investment. The consumption sectors produce $Y_j = e^{g_jt}L_j^\alpha K_j^{1-\alpha}$ for $j = G, S$, with
    $\alpha \in (0, 1)$ and $g_j \ge 0$. The investment good is produced as $Y_I = AK_I$ with $A > \delta$, and its price is normalized to $1$. All markets are competitive, and wages and the
    rental rate $R$ equalize across sectors.
- *Market clearing.* $L = L_G + L_S$ and $K = K_G + K_S + K_I$; $Y_j = X_j$ for $j = G, S, I$, where $X_j = N\int_0^1x^i_j\,di$ for $j = G, S$; $N\int_0^1a_i\,di = K$; and $r = R - \delta$.

A *dynamic competitive equilibrium* is a path of households' per-capita expenditures, wealth and consumption quantities, of prices $P_G, P_S$, the
wage $w$, the interest rate $r$ and the rental rate $R$, and of the factor allocations $L_G, L_S, K_G, K_S, K_I$, consistent with household and firm optimization, perfect
competition and these market-clearing conditions.

## Depends on

- [Expenditure system of price-independent generalized linear preferences](expenditure-system-of-pigl-preferences.md)

## Proof depends on

None.

## Sources

- T. Boppart, "Structural change and the Kaldor facts in a growth model with relative price effects and non-Gorman preferences", *Econometrica* 82(6):2167–2196, 2014, <https://doi.org/10.3982/ECTA11354>, Section 3, equations (1)–(11) and Definition 1 (printed pp.2173–2177).
