# Kapralov–Lee–Musco–Musco–Sidford: spectral sparsification in dynamic streams

Kapralov, Lee, Musco, Musco and Sidford showed that a randomized linear sketch of the edge-incidence vector of an $n$-vertex graph, of dimension $n\,\mathrm{polylog}(n)/\varepsilon^2$ and maintainable under edge insertions and deletions in one pass, suffices to recover a $(1 \pm \varepsilon)$ spectral sparsifier of the final graph.

**Theorem (Kapralov–Lee–Musco–Musco–Sidford, 2017).** Fix $n \ge 2$ and let $N = \binom{n}{2}$, indexing the coordinates of $\mathbb{R}^{N}$ by unordered pairs of vertices. A *dynamic graph stream* is a sequence of updates, each inserting or deleting one edge $\{u, v\}$ (adding $+1$ or $-1$ to coordinate $\{u, v\}$), such that the final vector $x_G$ is the $\{0, 1\}$-valued edge-indicator vector of a simple undirected graph $G$ on the vertex set $[n]$. For every $\varepsilon \in (0, 1)$ there are a distribution over linear maps $\Pi \colon \mathbb{R}^{N} \to \mathbb{R}^{s}$ with

$$
s = O\bigl(n\,\varepsilon^{-2}\,\mathrm{polylog}(n)\bigr),
$$

chosen independently of the stream, and a recovery algorithm such that, for every simple graph $G$ on $[n]$, given $\Pi x_G$ the algorithm outputs, with probability at least $1 - n^{-c}$ for a constant $c > 0$, a graph $H$ on $[n]$ with nonnegative edge weights and $O(n\,\varepsilon^{-2}\,\mathrm{polylog}(n))$ edges such that

$$
(1 - \varepsilon)\, z^{\top} L_G z \le z^{\top} L_H z \le (1 + \varepsilon)\, z^{\top} L_G z \quad \text{for all } z \in \mathbb{R}^{n},
$$

where $L_G$ and $L_H$ are the Laplacians. Since $\Pi x_G$ is linear in $x_G$, it can be maintained in one pass over the stream by adding $\pm \Pi e_{\{u,v\}}$ at each update. This page states the sketch dimension, as the source does; a bound in bits additionally requires fixing the precision of the sketch coefficients and the storage of the randomness that defines $\Pi$.

## Expansion

The recovery samples edges with probabilities proportional to upper bounds on their effective resistances. Using a chain of coarse sparsifiers for the graphs $G$ regularized by multiples $\gamma I$ of the identity, for geometrically decreasing $\gamma$, each built from the sketch with the help of the previous one, the algorithm can estimate the effective resistance of every edge; it then uses $\ell_2$-heavy-hitter sketches of the edge-incidence vectors projected through the current approximate pseudoinverse to recover the edges whose resistances are large at each sampling rate, and reweights them by the inverse sampling probabilities. Nonnegativity of the final edge weights is what makes the Laplacian quadratic forms nonnegative and the two-sided spectral inequality meaningful.

Key unstated prerequisites needed before this node is ready for formalization:

- Graph Laplacians, spectral approximation and sparsification by effective-resistance sampling.
- Linear sketches of dynamic graph streams and $\ell_2$ heavy-hitter recovery from them.
- The regularization chain: a $(1 \pm \varepsilon)$-approximation of $L_G + \gamma I$ yields usable resistance estimates for $L_G + (\gamma/2) I$.

## Depends on

- [Spectral approximation of graphs](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/spectral-sparsification/spectral-approximation-of-graphs.md)

## Proof depends on

- [Spectral approximation of graphs](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Spectral sparsification by effective-resistance sampling](../../../../graph-algorithms/graph-algorithm-bounds/spectral-sparsification-by-effective-resistance.md)
- [Ahn-Guha-McGregor linear sketches recover a spanning forest from dynamic graph streams](../optimal-distinct-elements-and-lp-sampling/linear-sketches-for-graph-connectivity.md)

## Sources

- M. Kapralov, Y. T. Lee, C. N. Musco, C. P. Musco and A. Sidford, “Single Pass Spectral Sparsification in Dynamic Streams”, *SIAM Journal on Computing* 46(1) (2017), 456–477, [doi:10.1137/141002281](https://doi.org/10.1137/141002281) (main theorem).
