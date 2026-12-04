---
declaration: theorem
---

# Matching and cross-partition Hadamard block estimates

For $S\in\mathcal S$ and $A\in\mathcal V_i$, one has $\nu(P_SV_iP_A)=\sqrt q$. If $j\ne i$, then $\|P_SV_jP_A\|_{\mathrm{op}}\le q^{15/32}$.

## Proof sketch

The matching block has the explicit rank-one factorization. For the cross block, split $A$ by the $j$-partition. Each piece has norm $\sqrt{m|A\cap B|}\le q^{15/32}$. The pieces have disjoint coordinate domains and orthogonal ranges. Expanding squared norms gives $\|\sum_B T_Bx\|^2=\sum_B\|T_BP_Bx\|^2\le q^{15/16}\sum_B\|P_Bx\|^2\le q^{15/16}\|x\|^2$.

## Depends on

- [Hadamards associated to the graph partitions](permuted-hadamard-family.md)

## Proof depends on

- [Rank-one blocks and orthogonal ranges of the base Hadamard](base-hadamard-rank-one-blocks.md)
- [Counts and intersections of graph partitions](graph-partition-intersections.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Lemma1,(2.1)–(2.3), printed p95; complete proof pp105–107.
