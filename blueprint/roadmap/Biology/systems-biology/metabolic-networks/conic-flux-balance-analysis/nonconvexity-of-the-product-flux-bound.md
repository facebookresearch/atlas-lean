# Nonconvexity of the product flux bound

This page concerns reactions whose flux is limited by several substrates, each through its own Michaelis–Menten bound, when these individual bounds are combined into one bound on the reaction flux by taking their product. It asks about the geometry of the resulting constraint set.

**Several substrates.** In a metabolic network with fluxes $v$ and metabolite concentrations $z \ge 0$, let reaction $i$ have $p_i \ge 2$ substrates, and let $\sigma_k(i)$ be the index of its $k$-th substrate metabolite, for $k = 1, \dots, p_i$. For each substrate, an intermediate flux $v_{ik}$ is limited by Michaelis–Menten kinetics with maximal rate $V_{ik}^{\max} > 0$ and Michaelis constant $K_{ik}^m > 0$. The flux of reaction $i$ is $v_i$, and the product bound is the constraint on the variables $(v_i, v_{i1}, \dots, v_{ip_i})$ that $v_i$ is at most the product of the intermediate fluxes.

**Proposition.** If reaction $i$ has $p_i \ge 2$ substrates with individual bounds $v_{ik} \le V_{ik}^{\max} z_{\sigma_k(i)}/(K_{ik}^m + z_{\sigma_k(i)})$, the product bound $v_i \le \prod_k v_{ik}$ is nonconvex.

## Depends on

- [Michaelis constant](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md)

## Proof depends on

None.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Section 2, remark on Equation (3b), <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).
