# Vazirani–Yannakakis: computational complexity of the Hylland–Zeckhauser scheme

Hylland–Zeckhauser equilibria of one-sided matching markets with linear utilities can be forced to be irrational, so they admit no convex-programming formulation; computing one is in FIXP; and when each agent's utilities take only two values an equilibrium can be computed in strongly polynomial time.

**Theorem (Vazirani and Yannakakis, 2025).** A one-sided matching market has $n$ agents and $n$ goods, and agent $i$ has rational utility $u_{ij}$ for good $j$. For allocations $x=(x_{ij})\ge0$ and prices $p\in\mathbb R^n_{\ge0}$, the size, cost and value of agent $i$'s bundle are $\sum_j x_{ij}$, $\sum_j p_jx_{ij}$ and $\sum_j u_{ij}x_{ij}$. The pair $(x,p)$ is a Hylland–Zeckhauser equilibrium if $\sum_i x_{ij}=1$ for every good $j$, every agent's bundle has size $1$, and every agent's bundle maximizes value among bundles of size $1$ and cost at most her budget of $1$. Equilibria always exist (Hylland and Zeckhauser). Prices are determined only up to a family of transformations: for every $a>0$ with $1+a(\min_j p_j-1)\ge0$, the prices $p'_j=1+a(p_j-1)$ support the same allocation, because a bundle of size $1$ costs $\sum_jp'_jx_{ij}=1+a(\sum_jp_jx_{ij}-1)$, so exactly the same size-one bundles are affordable. Following the source, equilibria are counted with the normalization that the minimum price of a good is $0$, which fixes the scale; distinct equilibria then correspond to distinct pairs of an allocation and a normalized price vector. Then:

1. There is an instance with $4$ agents and $4$ goods and integer utilities, some entries being a sufficiently large negative integer (all may be shifted to be nonnegative without changing the equilibria), that has exactly two normalized equilibria, with two different allocations; in both, the allocations to agents and the prices of goods, other than the zero-priced good, are all irrational. Consequently the set of equilibrium allocations of this instance consists of exactly two points and is not convex, so no convex program in variables that include the allocation has the equilibrium allocations as its set of optimal solutions, since the projection of a convex set is convex; and since its equilibria are irrational, no formulation by a rational linear or rational convex program of Eisenberg–Gale type, whose solutions are rational for rational data, exists either.
2. The problem of computing a Hylland–Zeckhauser equilibrium is in FIXP; in particular, some equilibrium can always be expressed with algebraic numbers. The problem of computing an approximate equilibrium is in PPAD.
3. If every agent $i$ has utilities in a two-element set $\{a_i,b_i\}$ with $0\le a_i<b_i$ (the two values may differ across agents), an equilibrium can be computed in strongly polynomial time.

## Expansion

Replacing an agent's utilities by $s\,u_{ij}+h$ with $s>0$ and $h\ge0$ does not change the equilibria, because bundles have size $1$; so a bivalued instance is equivalent to one with utilities in $\{0,1\}$. That case is solved by a maximum matching, a minimum vertex cover and a simplified combinatorial market algorithm, all strongly polynomial. Optimal bundles at given prices are classified through the dual of each agent's bundle linear program. Every rescaling $p\mapsto 1+a(p-1)$ preserves the equilibrium conditions, which is why a normalization is needed before equilibria can be counted. In the irrational example this classification forces, in each of the two cases for the agents' optimal goods, quadratic relations among the prices whose solutions involve square roots of $17$ and of $113$. Membership in FIXP writes the equilibrium as a fixed point of an algebraic map built from price adjustment and the optimal-bundle characterization.

Key unstated prerequisites needed before this node is ready for formalization:

- existence of Hylland–Zeckhauser equilibria via a fixed-point theorem
- the class FIXP of real fixed-point problems of algebraic circuits
- linear-programming duality for the optimal-bundle problem with size and cost constraints
- bipartite maximum matching and minimum vertex cover

## Depends on

- [Constrained allocation problems and pseudo-market equilibrium](constrained-allocation-problems-and-pseudo-market-equilibrium.md)
- [Pseudo-market equilibrium assignments are equal-type envy-free](pseudo-market-equilibrium-assignments-are-equal-type-envy-free.md)

## Proof depends on

- [Constrained allocation problems and pseudo-market equilibrium](constrained-allocation-problems-and-pseudo-market-equilibrium.md)
- [Pseudo-market equilibrium assignments are equal-type envy-free](pseudo-market-equilibrium-assignments-are-equal-type-envy-free.md)

## Sources

- Vijay V. Vazirani and Mihalis Yannakakis, "Computational complexity of the Hylland–Zeckhauser mechanism for one-sided matching markets", SIAM Journal on Computing 54(2), 2025, pp. 193–232, [https://doi.org/10.1137/23M157586X](https://doi.org/10.1137/23M157586X) (main results, stated in the abstract).
- Vijay V. Vazirani and Mihalis Yannakakis, "Computational complexity of the Hylland–Zeckhauser scheme for one-sided matching markets", preprint, [https://arxiv.org/abs/2004.01348v6](https://arxiv.org/abs/2004.01348v6) ( Definition 2, Theorem 3, Lemma 14, Theorem 15, Theorem 18 with Table 1, Corollary 19 and Theorem 27).
