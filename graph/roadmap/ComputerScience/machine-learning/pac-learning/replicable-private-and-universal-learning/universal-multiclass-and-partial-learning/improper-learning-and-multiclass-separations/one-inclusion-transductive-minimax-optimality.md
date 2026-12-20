# Transductive factor-2 optimality of the one-inclusion hypergraph predictor

For every multiclass hypothesis class $\mathcal{H}$, the transductive minimax error $\varepsilon_{\mathcal{H}}(m)$ on $m$ points is sandwiched within a factor of $2$ by the worst-case one-inclusion hypergraph edge density $\mu_{\mathcal{H}}(m) / m$, and the deterministic one-inclusion hypergraph predictor attains the upper bound.

Let $m \ge 2$ be an integer and let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a nonempty multiclass hypothesis class. For any finite subset $V \subseteq \mathcal{H}|_U$ on $U = (x_1, \dots, x_m) \in \mathcal{X}^m$, let $E(G(V))$ be the collection of non-singleton hyperedges ($|e| \ge 2$) of the one-inclusion hypergraph $G(V)$, and define the **maximal average hyperedge weight**

$$
\mu_{\mathcal{H}}(m) = \sup_{U \in \mathcal{X}^m} \sup_{\substack{V \subseteq \mathcal{H}|_U \\ 1 \le |V| < \infty}} \frac{1}{|V|} \sum_{e \in E(G(V))} |e|.
$$

Let $\varepsilon_{\mathcal{H}}(m) = \inf_{\mathcal{A}} \sup_{U \in \mathcal{X}^m,\; h^* \in \mathcal{H}} \mathbb{P}_{i \sim \mathrm{Unif}([m])}\bigl[\mathcal{A}(U_{-i}, h^*(U_{-i}))(x_i) \ne h^*(x_i)\bigr]$ denote the **transductive minimax error** on $m$ points (Daniely–Shalev-Shwartz Section 3). Then (Theorem 2 and Lemma 3)

$$
\frac{1}{2} \, \frac{\mu_{\mathcal{H}}(m)}{m} \le \varepsilon_{\mathcal{H}}(m) \le \frac{\mu_{\mathcal{H}}(m)}{m},
$$

and the upper bound $\mu_{\mathcal{H}}(m) / m$ is achieved by the deterministic one-inclusion hypergraph predictor using an orientation of $G(\mathcal{H}|_U)$ minimizing maximum out-degree (generalizing Haussler, Littlestone, and Warmuth's binary $d / m$ bound to arbitrary label sets).

## Depends on

- [One-inclusion graph and the one-inclusion graph predictor](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/one-inclusion-graph-predictor.md)
- [One-inclusion hypergraphs, orientations and out-degree](../list-learning-and-multiclass-pseudo-cubes/one-inclusion-hypergraph.md)

## Proof depends on

- [Edge density and bounded-outdegree orientations of one-inclusion graphs](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/one-inclusion-graph-edge-density.md)
- [Haussler-Littlestone-Warmuth expected error bound for the one-inclusion predictor](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/one-inclusion-predictor-error-bound.md)

## Sources

- D. Haussler, N. Littlestone, and M. K. Warmuth, *Predicting $\{0, 1\}$-functions on randomly drawn points*, Information and Computation 115(2) (1994), 248–292, Section 2 and Theorem 2.3. <https://doi.org/10.1006/inco.1994.1097>
- A. Daniely and S. Shalev-Shwartz, *Optimal learners for multiclass problems*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 287–316, Section 3, Theorem 2, and Lemma 3. <https://proceedings.mlr.press/v35/daniely14b.html>
