# Polynomial-time combined complexity of HED stream query evaluation

Evaluating any group-scoped Boolean taxonomic query over a temporally valid HED event stream terminates in polynomial combined time in the stream length, maximum contextualized tree size, schema size, and query size.

**Theorem.** Let $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$ be a finite HED schema, $\mathcal{E} = \{(t_k, d_k, e_k)\}_{k=1}^N$ a well-formed and temporally valid event stream with $M_{\mathrm{sc}}$ total temporal-scope markers whose contextualized expanded event trees $\hat{e}_k$ each have at most $M \ge 1$ nodes, and $Q \in \mathcal{Q}(\mathcal{S})$ a query with $|Q| \ge 1$ subformulas. Then computing the exact answer set $\llbracket Q \rrbracket_{\mathcal{S}}(\mathcal{E})$ is decidable in

$$
O\bigl(|V|(|V| + |E|) + (N + M_{\mathrm{sc}}) \log(N + M_{\mathrm{sc}}) + N \cdot M \cdot |Q|\bigr)
$$

worst-case time.

**Proof sketch.** This is an elementary combined-complexity analysis (following the query-evaluation framework of Abiteboul–Hull–Vianu 1995, Chapter 16) applied to the formal HED query semantics. Precompute the $|V| \times |V|$ reachability matrix of $(V, E)$ in $O(|V|(|V| + |E|))$ time for $O(1)$ atomic subsumption checks, and assemble all active contexts via the sweep-line algorithm in $O((N + M_{\mathrm{sc}})\log(N + M_{\mathrm{sc}}))$ time. For each event $k$, evaluate all $|Q|$ subformulas bottom-up across the at most $M$ subtrees of $\hat{e}_k$: atomic queries perform $O(1)$ leaf lookups plus child disjunction, Boolean connectives take $O(1)$ per subtree, and $[Q_1 \wedge \dots \wedge Q_r]$ checks the cached truth values of $Q_1, \dots, Q_r$ at each `Group` node and propagates upward by disjunction, totaling $O(N \cdot M \cdot |Q|)$ work.

## Depends on

- [Unambiguous query semantics and monotonicity of positive HED queries](hed-query-unambiguity-and-taxonomic-monotonicity.md)
- [Partial-order properties and polynomial-time decidability of DAG subsumption](dag-taxonomy-subsumption-partial-order-and-decidability.md)

## Proof depends on

- [Unambiguous query semantics and monotonicity of positive HED queries](hed-query-unambiguity-and-taxonomic-monotonicity.md)
- [Partial-order properties and polynomial-time decidability of DAG subsumption](dag-taxonomy-subsumption-partial-order-and-decidability.md)
- [Polynomial-time decidability of HED annotation well-formedness](hed-well-formedness-decidability.md)

## Sources

- K. Robbins, D. Truong, A. Jones, I. Callanan and S. Makeig, "Building FAIR functionality: annotating events in time series data using Hierarchical Event Descriptors (HED)", *Neuroinformatics* 20 (2022), 463–481, Section 3, [doi:10.1007/s12021-021-09537-4](https://doi.org/10.1007/s12021-021-09537-4).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, Chapter 16 (Complexity of query evaluation).
