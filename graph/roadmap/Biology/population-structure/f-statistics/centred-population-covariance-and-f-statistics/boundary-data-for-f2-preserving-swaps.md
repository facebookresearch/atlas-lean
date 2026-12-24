# When a subgraph swap preserves f2 in every surrounding graph

Let $A$ be a nonempty finite directed acyclic graph. Its inputs $I$ are all the vertices with no incoming edges. Choose a set of outputs $B$ containing every vertex with no outgoing edges. An input may also be an output. Each edge $e$ has a drift length $\ell_e\ge 0$ and a proportion $\gamma_e\ge 0$. The incoming proportions at each non-input sum to one.

Give each directed path $\pi$ in $A$ weight $q(\pi)=\prod_{e\in\pi}\gamma_e$, with weight one for the empty path at a vertex. For $b\in B$, $i\in I$ and $e\in E(A)$, let $T_{bi}$ be the total weight of paths from $i$ to $b$ and $L_{be}$ the total weight of paths from any input to $b$ that use $e$.

The boundary data are the matrix $T$ of input proportions and the matrix $K$ of second moments of drift within $A$:

$$K_{bc}=\sum_{e\in E(A)}L_{be}L_{ce}\ell_e\qquad (b,c\in B).$$

An attachment adds finitely many vertices and edges, possibly none. Each added edge joins two new vertices, goes from a new vertex to an input, or goes from an output to a new vertex. The completed graph must be acyclic with one root, nonnegative lengths and proportions, incoming proportions summing to one at each non-root vertex, and distinctly labelled leaves. A path may leave $A$ and return at another input.

On the completed graph use a [drift model](../patterson-s-f-statistics/drift-model.md) on a measure space $(\Omega,\mu)$ with square-integrable real root frequency $r$ and pairwise orthogonal square-integrable real increments $\delta_e$ satisfying $\int\delta_e^2\,d\mu=\ell_e$. The [frequencies](../patterson-s-f-statistics/freq.md) at the root and at each non-root vertex $v$ are respectively

$$p_{\mathrm{root}}=r,\qquad p_v=\sum_{e=(w\to v)}\gamma_e(p_w+\delta_e).$$

**Criterion.** For two such subgraphs with the same named input and output sets, the following are equivalent:

1. Their matrices $T$ and $K$ agree entry by entry.
2. In every common attachment, every pair of drift models on the two completed graphs gives the same [f2](../patterson-s-f-statistics/f2.md) for every pair of labelled leaves. The models may use different measure spaces.

An attachment is common if it completes both graphs with the same added vertices, edges, lengths and proportions, and the same leaves with the same labels, including any leaves in $B$.

## Depends on

- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [Allele frequency of a population in the drift model](../patterson-s-f-statistics/freq.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)

## Proof depends on

- [f2 in the drift model](../patterson-s-f-statistics/f2-freq.md)
- [Drift model on the edge set with given weights and lengths](../../admixture-graph-models/identifiability-of-admixture-graph-edge-lengths/of-len.md)

## Expansion

- The decomposition of output frequencies into input frequencies and drift along internal edges.
- Acyclicity after replacing the subgraph by the nonzero input-to-output dependencies at outputs outside $I$.
- Recovery of both boundary matrices from the leaf f2 matrix of a single attachment.

## Sources

- ATLAS, `library/Domains/Biology/PopulationGenetics/FStatistics.lean`, `DriftModel`, `DriftModel.freq` and `f2`, for the second-moment model and the frequency and f2 conventions. The criterion for all attachments is derived here.
