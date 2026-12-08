# Multiclass shifting controls projections and average degree while dimensions can rise

Multiclass shifting preserves cardinality, never increases projection sizes $|H|_S|$ onto any coordinate subset $S$, and never decreases the modified average degree $\operatorname{avd}'(H)$ of the one-inclusion hypergraph, even though Natarajan, DS, and Pollard dimensions can strictly increase under shifting.

Let $n \ge 1$, $p \ge 2$, $H \subseteq [p]^n$ be finite and nonempty, and let $i \in \{1, \dots, n\}$. Define the modified average degree $\operatorname{avd}'(H) = \frac{1}{|H|} \sum_{e \in E(G(H))} (|e| - 1)$ (summing over all hyperedges of $G(H)$). Then under the multiclass shifting operator $S_i$:

1. **Cardinality and projection monotonicity (Claim 22).** $|S_i(H)| = |H|$, and for every coordinate subset $S \subseteq \{1, \dots, n\}$,

$$
|S_i(H)|_S| \le |H|_S|.
$$

Consequently, shifting does not increase the exponential dimension $d_E(H)$, the largest $k$ such that $|H|_S| \ge 2^k$ for some $S \in [n]^k$ (Definition 21, Corollary 23).
2. **Average-degree monotonicity (Claim 26).** The modified average degree is nondecreasing under shifting:

$$
\operatorname{avd}'\bigl(S_i(H)\bigr) \ge \operatorname{avd}'(H).
$$

3. **Failure of dimension monotonicity (Example 19).** Unlike binary shifting, multiclass shifting can strictly **increase** the Natarajan, DS, and Pollard dimensions: for $H = \{(1,1), (1,0), (0,1), (2,0), (0,2)\} \subseteq [3]^2$, all three dimensions equal $1$, whereas $S_1(H) = \{(1,1), (0,0), (0,1), (1,0), (0,2)\}$ contains $\{0, 1\}^2$ and has all three dimensions equal to $2$.

## Depends on

- [Multiclass shifting operator](multiclass-shifting-operator.md)
- [One-inclusion hypergraphs, orientations and out-degree](../list-learning-and-multiclass-pseudo-cubes/one-inclusion-hypergraph.md)

## Proof depends on

- [Multiclass shifting operator](multiclass-shifting-operator.md)

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Example 19, Claim 22, Corollary 23, and Claim 26. <https://doi.org/10.1109/FOCS54457.2022.00093>
