# Negative triangles in tripartite weighted graphs

Let $I$, $J$ and $K$ be arbitrary sets, which need not be finite or of equal size and may be empty, and let $A \in (\mathbb{Z} \cup \{+\infty\})^{I \times K}$, $B \in (\mathbb{Z} \cup \{+\infty\})^{K \times J}$ and $C \in (\mathbb{Z} \cup \{+\infty\})^{I \times J}$ be the edge weights of a tripartite graph with parts $I, J, K$, where an entry $+\infty$ means that the edge is absent. No bound is imposed on the integer weights. A triple $(i, j, k) \in I \times J \times K$ is a **negative triangle** when the three edges it selects are present, that is $A_{ik}$, $B_{kj}$ and $C_{ij}$ are all finite, and

$$
A_{ik} + B_{kj} + C_{ij} < 0 .
$$

Equivalently, take three distinct vertices $u_0, u_1, u_2$ standing for $i$, $k$ and $j$, with weight $A_{ik}$ from $u_0$ to $u_1$, weight $B_{kj}$ from $u_1$ to $u_2$, weight $C_{ij}$ from $u_2$ to $u_0$, and weight $+\infty$ on every other ordered pair of these vertices, the diagonal included. Then $(i, j, k)$ is a negative triangle exactly when the list $u_0, u_1, u_2, u_0$ is a [negative cycle](../floyd-warshall-algorithm/is-negative-cycle.md) for these weights.

## Remarks

The source's claims beyond the statement above. Vassilevska Williams and Williams pose the negative triangle problem over a general $(\min, \odot)$ structure, with weights in a set $[-M, M] \cup \{-\infty, +\infty\}$ and the condition $(w(i,k) \odot w(k,j)) + w(i,j) < 0$ (§2, paragraph on negative triangles over structures, p. 27:7); the statement above is the case where $\odot$ is ordinary addition and the weights are integers or $+\infty$, with no bound $M$ and no weight $-\infty$. **Negative triangle detection** asks whether some triple $(i, j, k)$ is a negative triangle (same place). The all-pairs version, called **all pairs negative triangles (APNT)** on the pages that use it, asks for every pair $(i, j) \in I \times J$ whether some $k \in K$ makes $(i, j, k)$ a negative triangle (compare the paragraph after Lemma 4.2, p. 27:16, on determining the pairs that lie on a negative triangle); [All pairs negative triangles by blocking](all-pairs-negative-triangles-by-blocking.md) solves it with a procedure that finds negative triangles.

## Sources

- V. Vassilevska Williams and R. Williams, "Subcubic Equivalences Between Path, Matrix, and Triangle Problems", Journal of the ACM 65(5), Article 27, 2018, §2, paragraph on negative triangles over structures (p. 27:7), and the paragraph after Lemma 4.2 (p. 27:16).
