# Dual sensitivities of CFBA to kinetic parameters

This page concerns the optimal value of conic flux balance analysis (CFBA) as a function of the Michaelis–Menten parameters of its kinetic flux bounds. It asks how the rate of change of this optimal value with each maximal rate and each Michaelis constant can be read off.

**Setting.** In a metabolic network with stoichiometric matrix $S$, fluxes $v \in \mathbb{R}^n$ and metabolite concentrations $z \ge 0$, CFBA maximizes a linear objective $c^\top v$ (with $c \in \mathbb{R}^n_+$) subject to $Sv = 0$, linear flux bounds $\underline{v} \le v \le \bar{v}$, linear concentration bounds $\underline{z} \le z \le \bar{z}$, and one cone constraint for each reaction $i$ in a set $Q$. Let $F$ denote the optimal objective value of CFBA.

**Kinetic flux bound.** Reaction $i \in Q$ is limited by Michaelis–Menten kinetics in its substrate $z_{\sigma(i)}$, where $\sigma(i)$ is the index of the substrate metabolite of reaction $i$, with maximal rate $V_i^{\max} > 0$ and Michaelis constant $K_i^m > 0$: $v_i \le V_i^{\max} z_{\sigma(i)}/(K_i^m + z_{\sigma(i)})$. In CFBA this bound is written as the second-order cone constraint

$$\left\| \begin{pmatrix} V_i^{\max} z_{\sigma(i)} \\ K_i^m v_i \\ V_i^{\max} K_i^m \end{pmatrix} \right\|_2 \le V_i^{\max} z_{\sigma(i)} - K_i^m v_i + V_i^{\max} K_i^m \qquad \text{(Equation 4)},$$

where $\|\cdot\|_2$ is the Euclidean norm.

**Dual multipliers.** In the conic dual of CFBA, the constraint (4) for reaction $i$ has dual multipliers $\Phi_{:i} = (\Phi_{1i}, \Phi_{2i}, \Phi_{3i}) \in \mathbb{R}^3$, one for each entry of its left-hand side, and $\phi_i \ge 0$, for its right-hand side, which satisfy $\|\Phi_{:i}\|_2 \le \phi_i$. Assume that strong duality holds between CFBA and its dual (for example, under Slater's condition), so that, at an optimal primal solution $(v, z)$ and optimal dual multipliers, $\phi_i$ is the sensitivity (derivative) of $F$ to perturbations of the right-hand side of (4), and $\Phi_{ji}$ is the sensitivity of $F$ to perturbations of the $j$-th entry of its left-hand side.

**Proposition.** Under these assumptions, conic duality yields sensitivities of the optimum to $V_i^{\max}$ and $K_i^m$: for each $i \in Q$,

$$\frac{dF}{dV_i^{\max}} = \Phi_{1i} z_{\sigma(i)} + \Phi_{3i} K_i^m + \phi_i \big(K_i^m + z_{\sigma(i)}\big), \qquad \frac{dF}{dK_i^m} = \Phi_{2i} v_i + \Phi_{3i} V_i^{\max} + \phi_i \big(V_i^{\max} - v_i\big).$$

## Depends on

- [Michaelis constant](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md)
- [SOC form of a Michaelis–Menten flux bound](soc-form-of-a-michaelis-menten-flux-bound.md)
- [Conic flux balance analysis as an SOCP](conic-flux-balance-analysis-as-an-socp.md)

## Proof depends on

- [SOC form of a Michaelis–Menten flux bound](soc-form-of-a-michaelis-menten-flux-bound.md)
- [Conic flux balance analysis as an SOCP](conic-flux-balance-analysis-as-an-socp.md)

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Section 3.2, dual problem (10) and Equations (11a)–(11b), <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).
