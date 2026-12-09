# Differential information economy and quasi-equilibrium

Let $E$ be an ordered Hausdorff locally convex space: a real ordered vector space with a Hausdorff locally convex topology for which the positive cone $E_+$ is closed. Let $\Omega$ be a nonempty finite set of states of nature, and give $E^\Omega$ the product topology and product order. For a partition $\mathcal P$ of $\Omega$, an element $x \in E^\Omega$ is *$\mathcal P$-measurable* if $x(s) = x(s')$ whenever $s$ and $s'$ lie in the same cell of $\mathcal P$.

A *differential information economy* with commodity space $E^\Omega$ is a family $\mathcal E = [(\mathcal H_i, P_i, w_i)_{i \in I}]$ with a finite set of agents $I = \{1, \dots, n\}$, where for each agent $i$:

- $\mathcal H_i$ is a partition of $\Omega$, agent $i$'s private information;
- the consumption set is

    $$X_i = \{x \in E^\Omega_+ : x \text{ is } \mathcal H_i\text{-measurable}\};$$

- $P_i : X_i \to 2^{X_i}$ is a strict preference relation, $P_i(x)$ being the bundles agent $i$ prefers to $x$;
- $w_i \in X_i$ is the initial endowment, with $\sum_{i} w_i \ne 0$.

An *allocation* is a list $(x_i)_{i \in I}$ with $x_i \in X_i$. It is *feasible* if $\sum_i x_i = \sum_i w_i$, *individually rational* if $w_i \notin P_i(x_i)$ for each $i$, and *Pareto optimal* if it is feasible and no feasible allocation $(x'_i)$ has $x'_i \in P_i(x_i)$ for every $i$. A *quasi-equilibrium* is a pair $((x_i)_{i \in I}, p)$ of a feasible allocation and a nonzero continuous linear functional $p$ on $E^\Omega$ such that, for each $i$, $p\, x_i \le p\, w_i$, and $p\, y \ge p\, w_i$ whenever $y \in P_i(x_i)$. It is *non-trivial* if $p\, w_i > \inf\{p\, y : y \in X_i\}$ for some $i$. An *equilibrium* is a quasi-equilibrium in which $y \in P_i(x_i)$ implies $p\, y > p\, w_i$.

Feasibility requires exact market clearing, with no free disposal, and the price functional is not required to be positive; Pareto optimality is relative to the given information structure.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Podczeck and N. C. Yannelis, "Equilibrium theory with asymmetric information and with infinitely many commodities", *Journal of Economic Theory* 141:152–183, 2008, <https://doi.org/10.1016/j.jet.2007.09.011>: Section 2 (ordered spaces, Riesz spaces, order ideals, quasi-interior points) and Section 3 (the differential information economy, allocations, quasi-equilibrium and equilibrium, assumptions (A1)–(A7) and Theorem 1).
