# Lee–Sun linear-sized spectral sparsifiers in almost-linear time

Lee and Sun showed that linear-sized spectral sparsifiers, previously constructed in quadratic or cubic time, can be built in almost-linear time: for every $\varepsilon$ and $q \ge 10$, a $(1 + \varepsilon)$-sparsifier with $O(qn/\varepsilon^2)$ edges is found in time $m\, n^{O(1/q)}$ up to polylogarithmic factors.

**Theorem (Lee and Sun, 2018).** For an undirected graph $G$ on $n \ge 2$ vertices with nonnegative edge weights and Laplacian $L_G = \sum_{e = uv} w_e (\chi_u - \chi_v)(\chi_u - \chi_v)^{\mathsf T}$ (edges of weight zero may be discarded), a weighted graph $H$ with nonnegative weights on the same vertex set is a *$(1 + \varepsilon)$-spectral sparsifier* of $G$ if

$$
(1 - \varepsilon)\, x^{\mathsf T} L_G\, x \le x^{\mathsf T} L_H\, x \le (1 + \varepsilon)\, x^{\mathsf T} L_G\, x \quad \text{for all } x \in \mathbb{R}^{n}.
$$

There are an absolute constant $c$ and a randomized algorithm that, given such a graph $G$ with $m$ edges of positive weight (if $m = 0$ the empty graph is returned), an accuracy $\varepsilon \in (0, 1)$ below an absolute constant, and an integer $q \ge 10$, outputs with probability at least $1 - O(1/n)$ a $(1 + \varepsilon)$-spectral sparsifier of $G$ with $O(q n / \varepsilon^{2})$ edges, in time

$$
O\big( q\, m\, n^{c/q}\, \varepsilon^{-c}\, (\log n)^{c} \big),
$$

counting arithmetic operations on real numbers, with the approximate Laplacian solves and approximate inverse-power computations carried out to the accuracies specified in the source and their errors included in the guarantee.

## Expansion

The construction follows the potential-function method of Batson, Spielman and Srivastava, which adds one reweighted edge per step and controls the upper and lower barrier potentials $\operatorname{tr}(uI - A)^{-1}$ and $\operatorname{tr}(A - \ell I)^{-1}$. Lee and Sun replace these trace potentials by $\operatorname{tr}(uI - A)^{-q}$ and $\operatorname{tr}(A - \ell I)^{-q}$, which allows adding many edges in each of only $O(q\, n^{O(1/q)})$ rounds: in every round, edges are sampled independently with probabilities given by their relative leverage with respect to the current barriers, and matrix concentration shows that the barriers move by controlled amounts. Each round needs approximate leverage computations, done with fast Laplacian solvers and Johnson–Lindenstrauss projections, giving the almost-linear running time.

The formal plan isolates the barrier-shift lemma for the $q$-th power potentials, the concentration step for one round, and the leverage-estimation routine.

Key unstated prerequisites needed before this node is ready for formalization:

- Spectral approximation of graphs in the Loewner order and its equivalence with approximate preservation of the Laplacian quadratic form.
- The Batson–Spielman–Srivastava barrier argument showing existence of $(1+\varepsilon)$-sparsifiers with $O(n/\varepsilon^2)$ edges.
- Matrix concentration (matrix Chernoff or Freedman-type bounds) for sums of independent rank-one positive semidefinite matrices.
- Approximate effective-resistance (leverage score) computation in near-linear time via Laplacian solvers and random projections.

## Depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)

## Proof depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Batson–Spielman–Srivastava, vector form](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/exists-sparse-reweighting.md)
- [Spectral sparsification by effective-resistance sampling](spectral-sparsification-by-effective-resistance.md)

## Sources

- Y. T. Lee and H. Sun, "Constructing linear-sized spectral sparsification in almost-linear time", SIAM Journal on Computing 47(6) (2018), 2315–2336, [https://doi.org/10.1137/16m1061850](https://doi.org/10.1137/16m1061850) (main theorem, stated in the introduction).
