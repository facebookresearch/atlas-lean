# Basic economy with a vector lattice of commodities

An exchange economy $\mathcal{E}$ has $m$ consumers, a commodity space $X$ and a price space $X^*$. Consumer $i$ has a utility function $U_i : X_+ \to \mathbb{R}$ and an endowment $e_i \in X_+$, and $\bar e = \sum_i e_i$ is the social endowment. The economy is *basic* if:

1. $X$ is a vector lattice with a Hausdorff locally convex topology $\tau$;
2. $X^*$ is the topological dual of $X$ and is a sublattice of the order dual of $X$;
3. order intervals in $X$ are weakly compact;
4. each consumer's consumption set is the positive cone $X_+$;
5. each $e_i$ is positive and $\bar e$ is strictly positive, that is, the order ideal $\{x \in X : |x| \le k\bar e \text{ for some } k > 0\}$ is weakly dense in $X$;
6. each $U_i$ is $\tau$-continuous, strictly monotone and strictly concave;
7. each $U_i$ is Gateaux differentiable, with Gateaux derivative $DU_i(x)$ a strictly positive element of $X^*$, at every $x \in P_i'(\bar e)$.

A *feasible allocation* of $\bar e$ is a profile $x \in X_+^m$ with $\sum_i x_i = \bar e$. Here $P(\bar e) \subseteq X^m$ is the set of feasible Pareto optimal allocations of $\bar e$, $P'(\bar e)$ the subset of those with every $x_i \ne 0$, and $P_i(\bar e)$ and $P_i'(\bar e)$ their projections onto the $i$-th coordinate. An *equilibrium* of $\mathcal{E}$ is a feasible allocation $x$ and a nonzero price $p \in X^*_+$ such that each $x_i$ maximizes $U_i$ over $\{y \in X_+ : p \cdot y \le p \cdot e_i\}$.

The source uses equilibrium without a formal definition; it characterizes it, through the welfare theorems, as a Pareto optimal allocation with a supporting price that satisfies the budget equations $p \cdot (x_i - e_i) = 0$. The standard competitive definition above is supplied here as a convention; its equivalence with that characterization is the source's and is not proved on this site.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Shannon and W. R. Zame, "Quadratic concavity and determinacy of equilibrium", *Econometrica*, 2002, <https://doi.org/10.1111/1468-0262.00298>: Section 2, assumptions A1–A7, and Section 4 (equilibrium and the budget equations). Read from the working paper dated September 22, 1999, revised January 12, 2001, on the first author's university page; the published version is not held, and differences from it are unassessed.
