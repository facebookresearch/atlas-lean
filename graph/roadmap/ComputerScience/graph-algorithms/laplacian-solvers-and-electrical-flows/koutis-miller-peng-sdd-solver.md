# Koutis–Miller–Peng nearly m log n SDD solver

Koutis, Miller and Peng showed that a symmetric diagonally dominant linear system with $m$ nonzero entries can be solved to relative accuracy $\varepsilon$ in the matrix norm in expected time $O(m \log n \log(1/\varepsilon))$, up to factors polynomial in $\log \log n$.

**Theorem (Koutis, Miller and Peng, 2011).** A real symmetric $n \times n$ matrix $M$ is *symmetric diagonally dominant* (SDD) if $M_{ii} \ge \sum_{j \ne i} |M_{ij}|$ for every $i$; it is then positive semidefinite, and $\lVert y \rVert_M = \sqrt{y^{\mathsf T} M y}$ is a seminorm, which vanishes exactly on the kernel of $M$. There are an absolute constant $c$ and a randomized algorithm that, given an SDD matrix $M$ with $m$ nonzero entries (in sparse form), a vector $b$ in the column space of $M$ and $\varepsilon \in (0, 1/2)$, returns $x \in \mathbb{R}^n$ such that, with probability at least $1 - 1/n$,

$$
\lVert x - \bar{x} \rVert_M \le \varepsilon\, \lVert \bar{x} \rVert_M ,
$$

where $\bar{x} = M^{+} b$ is the minimum-norm solution of $M \bar{x} = b$; the component of $x - \bar x$ in the kernel of $M$ is not controlled by this guarantee. The expected running time is $O\big((m + n) \log n\, (\log \log n)^{c} \log(1/\varepsilon)\big)$ for $n \ge 3$ (and $O(m + 1)$ for $n \le 2$), counting arithmetic operations on real numbers.

## Expansion

The solver first reduces SDD systems to graph Laplacian systems by a standard doubling construction. It then builds a preconditioning chain $G = G_0, G_1, \dots, G_d$ of progressively smaller graphs and solves the system by recursive preconditioned Chebyshev iteration. Each $G_{i+1}$ is obtained from $G_i$ by an *incremental sparsifier*: a low-stretch spanning tree $T$ of $G_i$ is scaled up by a factor $\kappa$, and the off-tree edges are sampled with probabilities proportional to their stretch, which upper bounds their effective resistance; the result spectrally approximates $G_i$ within $O(\kappa)$ and has $n - 1 + O(m \log n / \kappa)$ edges up to $\log \log n$ factors. Greedy elimination of degree-one and degree-two vertices then shrinks the graph. Balancing $\kappa$ against the Chebyshev iteration count gives the stated bound.

Formalization needs the spectral-approximation calculus for preconditioning, the stretch-based sampling lemma, and the convergence of recursive preconditioned Chebyshev iteration.

Relation to earlier work: this improves the running time of the earlier nearly-linear-time solver of Spielman and Teng, which used a different preconditioner construction and a larger polylogarithmic factor; the statements differ quantitatively.

Key unstated prerequisites needed before this node is ready for formalization:

- Spectral approximation of graphs in the Loewner order and its use as a preconditioner bound for Chebyshev iteration.
- Sampling by upper bounds on effective resistances (here, stretches with respect to a spanning tree) preserves a spectral approximation with high probability.
- Existence and near-linear-time construction of spanning trees of total stretch $O(m \log n \log \log n)$.
- Partial Cholesky elimination of vertices of degree one and two, preserving the Laplacian structure of the Schur complement.

## Depends on

None.

## Proof depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Spectral sparsification by effective-resistance sampling](../graph-algorithm-bounds/spectral-sparsification-by-effective-resistance.md)
- [Edge stretch with respect to a spanning tree and edge lengths](../spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/dynamic-min-ratio-cycle-data-structures/edge-stretch-wrt-spanning-tree.md)

## Sources

- I. Koutis, G. L. Miller and R. Peng, "A nearly-m log n time solver for SDD linear systems", 2011 IEEE 52nd Annual Symposium on Foundations of Computer Science (FOCS 2011), 590–598, [https://doi.org/10.1109/focs.2011.85](https://doi.org/10.1109/focs.2011.85) (main theorem, the expected-time solver with accuracy in the $M$-norm, stated in Section 1; the incremental sparsifier and the preconditioning chain in the body).
