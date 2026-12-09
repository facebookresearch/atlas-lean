# Three-way Czekanowski index three-quarters bound

This page asks how large the three-way Czekanowski similarity of three species' gene-family count profiles can be when no gene family is present in all three species. The answer gives a justifiable threshold for pruning 3-way Czekanowski networks.

A 3-way network is a hypergraph $G = (V, E)$ whose edges are 3-element subsets $\{v_x, v_y, v_z\}$ of the node set. To weight an edge, represent each species by a vector of nonnegative feature counts (gene-family copy numbers). For species $X, Y, Z$, the entries $X_i$, $Y_i$ and $Z_i$ are the numbers of members of gene family $i$ in species $X$, $Y$ and $Z$. The three-way Czekanowski index is applied to these raw count vectors:

$$C_3(X,Y,Z) = \frac{\tfrac32\sum_i\left(\min(X_i, Y_i) + \min(X_i, Z_i) + \min(Y_i, Z_i) - \min(X_i, Y_i, Z_i)\right)}{\sum_i (X_i + Y_i + Z_i)}.$$

**Theorem.** If no gene family is present in all three species, i.e. $\sum_i \min(X_i, Y_i, Z_i) = 0$, then $C_3(X,Y,Z) \le \tfrac34$.

## Expansion

Apply the [Minimum inequality for three integers](minimum-inequality-for-three-integers.md) coordinatewise, with each vector in the role of $a$. Summing and adding the results shows that twice the sum of pairwise minima is at most $\sum_i (X_i + Y_i + Z_i)$ when the triple minima vanish. This gives the bound $C_3(X,Y,Z) \le \tfrac34$.

## Sources

- D. A. Weighill and D. A. Jacobson, "3-way networks: application of hypergraphs for modelling increased complexity in comparative genomics", *PLOS Computational Biology* 11 (2015), e1004079, Theorem 2. <https://doi.org/10.1371/journal.pcbi.1004079> (PMC4376783)
