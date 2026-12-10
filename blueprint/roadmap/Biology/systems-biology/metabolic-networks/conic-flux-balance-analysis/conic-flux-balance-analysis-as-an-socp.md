# Conic flux balance analysis as an SOCP

This page concerns conic flux balance analysis (CFBA), which extends flux balance analysis of a metabolic network with metabolite concentrations that are coupled to the fluxes through Michaelis–Menten kinetics. It asks to which class of optimization problems CFBA belongs.

**Setting.** In a metabolic network with stoichiometric matrix $S$ (one row per metabolite, one column per reaction), fluxes $v \in \mathbb{R}^n$ and metabolite concentrations $z \ge 0$, the steady state is $Sv = 0$. The linear flux bounds are $\underline{v} \le v \le \bar{v}$ and the linear concentration bounds are $\underline{z} \le z \le \bar{z}$. The vector $c \in \mathbb{R}^n_+$ selects and weights the fluxes to maximize. CFBA has both the steady-state fluxes $v$ and the concentrations $z$ as its variables.

**Kinetic flux bound.** Each reaction $i$ in a set $Q$ is limited by Michaelis–Menten kinetics in its substrate $z_{\sigma(i)}$, where $\sigma(i)$ is the index of the substrate metabolite of reaction $i$, with maximal rate $V_i^{\max} > 0$ and Michaelis constant $K_i^m > 0$: $0 \le v_i \le V_i^{\max} z_{\sigma(i)}/(K_i^m + z_{\sigma(i)})$. Writing $V = V_i^{\max}$, $K = K_i^m$, $z = z_{\sigma(i)}$ and $v = v_i$, this bound is the cone constraint

$$\left\| \begin{pmatrix} 2\sqrt{VK} \\ (V - v) - (K + z) \end{pmatrix} \right\|_2 \le (V - v) + (K + z),$$

where $\|\cdot\|_2$ is the Euclidean norm. A second-order cone program is an optimization problem with a linear objective and constraints of the form $\|Ax + b\|_2 \le c^\top x + d$.

**Proposition.** Maximizing a linear objective $c^\top v$ subject to $Sv = 0$, linear flux and concentration bounds, and the cone constraints above for $i \in Q$ is a second-order cone program.

## Depends on

- [Michaelis constant](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md)
- [SOC form of a Michaelis–Menten flux bound](soc-form-of-a-michaelis-menten-flux-bound.md)

## Proof depends on

- [SOC form of a Michaelis–Menten flux bound](soc-form-of-a-michaelis-menten-flux-bound.md)

## Expansion

Linear FBA cannot predict concentrations because fluxes are its only variables; CFBA keeps tractability while coupling fluxes to concentrations.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Section 3.2, problem (9), <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).
