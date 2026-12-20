# Bounded-outdegree one-inclusion orientations for finite-Natarajan classes on bounded menus

For every finite multiclass class $H \subseteq [p]^n$ ($p \ge 2$) of Natarajan dimension $d_N < \infty$, the one-inclusion hypergraph $G(H)$ admits an orientation with maximum out-degree at most $20 \, d_N \log p$.

Let $n \ge 1$, $p \ge 2$, and $d_N \ge 1$ be integers, and let $H \subseteq [p]^n$ be a finite nonempty class of labelings on $n$ coordinates with Natarajan dimension $\mathrm{Ndim}(H) \le d_N$. Then (Brukhim–Carmon–Dinur–Moran–Yehudayoff Lemma 17) there exists an orientation $\sigma$ of the one-inclusion hypergraph $G(H)$ whose maximum out-degree satisfies

$$
\operatorname{outdeg}(\sigma) \le 20 \, d_N \log p.
$$

Because multiclass shifting can increase the Natarajan dimension itself, the proof goes through the exponential dimension $d_E(H)$: Proposition 27 uses shifting (Claim 22, Corollary 23, and Claim 26) to prove $\operatorname{avd}(H) \le 4 d_E(H)$, Corollary 28 applies the greedy orientation argument of Lemma 13 to deduce an orientation with maximum out-degree at most $4 d_E(H)$, and Lemma 29 applies Haussler–Long Corollary 5 (via Natarajan's lemma) to bound $d_E(H) \le 5 d_N \log p$, yielding $4 \cdot 5 d_N \log p = 20 d_N \log p$.

## Depends on

- [One-inclusion hypergraphs, orientations and out-degree](../list-learning-and-multiclass-pseudo-cubes/one-inclusion-hypergraph.md)
- [Multiclass shifting controls projections and average degree while dimensions can rise](multiclass-shifting-controls-projections-and-average-degree.md)
- [Natarajan's lemma](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/natarajans-lemma.md)

## Proof depends on

- [Multiclass shifting controls projections and average degree while dimensions can rise](multiclass-shifting-controls-projections-and-average-degree.md)
- [Natarajan's lemma](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/natarajans-lemma.md)
- [Edge density and bounded-outdegree orientations of one-inclusion graphs](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/one-inclusion-graph-edge-density.md)

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Section 3, Lemma 13, Lemma 17, Proposition 27, Corollary 28, and Lemma 29. <https://doi.org/10.1109/FOCS54457.2022.00093>
