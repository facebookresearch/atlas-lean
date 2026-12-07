# SOC form of a weighted geometric-mean flux bound

This page concerns reactions whose flux is limited by several substrates, each through its own Michaelis–Menten bound. It asks whether a weighted geometric mean of the individual bounds, used as one bound on the reaction flux, fits second-order cone (SOC) optimization.

**Several substrates.** In a metabolic network with fluxes $v$ and metabolite concentrations $z \ge 0$, let reaction $i$ have flux $v_i$ and $p_i$ substrates, and let $\sigma_k(i)$ be the index of its $k$-th substrate metabolite, for $k = 1, \dots, p_i$. For each substrate, an intermediate flux $v_{ik} \ge 0$ is limited by Michaelis–Menten kinetics with maximal rate $V_{ik}^{\max} > 0$ and Michaelis constant $K_{ik}^m > 0$: $v_{ik} \le V_{ik}^{\max} z_{\sigma_k(i)}/(K_{ik}^m + z_{\sigma_k(i)})$. The numbers $\pi_{ik}$ are positive rational exponents (weights), one for each substrate.

Here $\|\cdot\|_2$ is the Euclidean norm. A constraint is SOC representable if it can be written with constraints of the form $\|Ax + b\|_2 \le c^\top x + d$, possibly with extra variables.

**Theorem.** For intermediate fluxes $v_{ik} \ge 0$, the weighted geometric-mean surrogate $v_i \le \prod_k v_{ik}^{\pi_{ik}}$ with $\sum_k \pi_{ik} \le 1$ is SOC representable (Equation 5), and for $p_i = 2$, $\pi_{i1} = \pi_{i2} = \tfrac12$ and $v_i \ge 0$ it is the hyperbolic constraint $v_i^2 \le v_{i1} v_{i2}$ with $v_{i1}, v_{i2} \ge 0$, i.e. $\big\|(2 v_i,\ v_{i1} - v_{i2})\big\|_2 \le v_{i1} + v_{i2}$ (Equation 6).

## Depends on

- [Michaelis constant](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md)

## Proof depends on

None.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Section 2, Equations (5)–(6), <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).
