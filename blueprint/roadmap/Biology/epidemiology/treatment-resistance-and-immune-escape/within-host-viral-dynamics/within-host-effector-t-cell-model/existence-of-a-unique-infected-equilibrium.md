# Existence of a unique infected equilibrium

This page asks when the within-host effector T-cell model has a steady state with a positive viral load. It also asks how many such states there are and how their coordinates are found.

**Model.** Viral load $V \ge 0$ and effector T cells $T > 0$ obey

$$\dot V = pV\Big(1 - \frac{V}{K}\Big) - c_T V T - cV, \qquad \dot T = s_T + r\,T\,G(V) - \delta_T T,$$

with replication rate $p$, carrying capacity $K$, non-immune clearance $c$, T-cell killing rate $c_T$, homeostatic supply $s_T$ and decay $\delta_T$ (so the uninfected T-cell level is $T_0 = s_T/\delta_T$), maximal activation rate $r$, and a bounded activation function with $G(0) = 0$ and $G'(V) > 0$ for $V > 0$ (for example the Hill function $G(V) = V^m/(V^m + k_T^m)$). All parameters are positive. An equilibrium is a point $(V, T)$ at which $\dot V = 0$ and $\dot T = 0$.

**Notation.** Let

$$\lambda = p - c - c_T T_0, \qquad V_{\max} = \frac{(p - c)K}{p}, \qquad G_0(V) := \frac{\delta_T}{r}\Big(1 - \frac{c_T T_0 K}{p\,(V_{\max} - V)}\Big).$$

**Theorem.** With $\lambda$, $V_{\max}$ and $G_0$ as above, an equilibrium $E^\ast = (V^\ast, T^\ast)$ with $V^\ast > 0$ exists if and only if $p > c$ and $\lambda > 0$, and it is then unique, with

$$T^\ast = \frac{p\,\big(V_{\max} - V^\ast\big)}{c_T K},$$

where $V^\ast$ is the unique root in $\big(0,\ V_{\max} - c_T T_0 K/p\big)$ of $G(V) = G_0(V)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

At a positive equilibrium the $V$-equation gives $T^\ast$ linearly in $V^\ast$, positive iff $V^\ast < V_{\max}$, which requires $p > c$; substituting into the $T$-equation gives $G(V^\ast) = G_0(V^\ast)$. Since $G_0$ strictly decreases on $(0, V_{\max})$ and $G$ strictly increases from $G(0) = 0$, the difference $G_0 - G$ is strictly decreasing and has a root iff $G_0(0) > 0$, i.e. iff $p - c > c_T T_0$, i.e. $\lambda > 0$. The root lies below the zero of $G_0$, which is $V_{\max} - c_T T_0 K/p$. Near $\lambda = 0$ the equilibrium viral load is very sensitive to parameters.

## Sources

- A. E. S. Almocera, G. Quiroz and E. A. Hernandez-Vargas, "Stability analysis in COVID-19 within-host model with immune response", Communications in Nonlinear Science and Numerical Simulation 95 (2021), 105584, Theorem 2 (Section 2.2), <https://doi.org/10.1016/j.cnsns.2020.105584>, PMCID: PMC7606083.
