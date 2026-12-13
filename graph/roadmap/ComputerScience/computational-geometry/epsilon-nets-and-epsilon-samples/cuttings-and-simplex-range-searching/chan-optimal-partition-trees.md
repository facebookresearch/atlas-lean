# Chan's optimal partition trees

A randomized construction builds, in O(n log n) expected time, a linear-size partition tree for n points in fixed dimension d whose simplex range queries take O(n^(1−1/d)) time with high probability, removing earlier polylogarithmic overheads.

**Theorem (Chan, 2012).** Fix $d \ge 2$. Let $P$ be a set of $n \ge 2$ points in $\mathbb{R}^d$. Points carry weights in a commutative semigroup $(\mathcal{G}, +)$ whose operation takes constant time; a query range $\gamma$ must be answered by $\sum_{p \in P \cap \gamma} w(p)$, or by a distinguished symbol meaning *empty* when $P \cap \gamma = \emptyset$ (a semigroup need not have an identity). There is a randomized algorithm that builds, in $O(n \log n)$ expected time on a real RAM, a data structure of size $O(n)$ with a deterministic query procedure such that for every fixed query simplex $\sigma$, with probability $1 - O(n^{-c})$ over the construction for some constant $c > 0$, the query $\sigma$ is answered in $O(n^{1-1/d})$ time.

The guarantee is probabilistic over the preprocessing and is stated per query; no verification step is claimed, so the structure is Monte Carlo with respect to its query-time bound (its answers are always correct). In the same semigroup model, Chazelle's lower bound shows that the exponent $1 - 1/d$ cannot be improved with linear storage.

## Expansion

Chan builds the tree with a new partition theorem: given a partition of the points into cells, one can refine every cell into constant-degree children so that, for every hyperplane $h$, the number of children crossed by $h$ exceeds its current crossing number by an amount small relative to the budget of that level. Summed over levels, the crossing bounds telescope to $O(n^{1-1/d})$ instead of accumulating a constant factor per level as in earlier partition trees.

The refinement uses a test set of hyperplanes and multiplicative reweighting together with cuttings of the weighted test hyperplanes; random sampling makes each level cost $O(n)$ expected time, giving $O(n \log n)$ overall. A query visits the children crossed by the boundary of $\sigma$ and adds the stored weights of the children inside $\sigma$.

Key unstated prerequisites needed before this node is ready for formalization:

- Simplicial partitions and crossing numbers
- Cuttings of weighted hyperplane sets and finite test sets
- Multiplicative reweighting

## Depends on

- [ε-net theorem](../epsilon-net-theorem.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)

## Proof depends on

- [ε-net theorem](../epsilon-net-theorem.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)

## Sources

- T. M. Chan, "Optimal partition trees", *Discrete & Computational Geometry* 47(4) (2012), 661–690, [https://doi.org/10.1007/s00454-012-9410-z](https://doi.org/10.1007/s00454-012-9410-z) (main theorem: O(n) space, O(n log n) preprocessing and O(n^{1-1/d}) query time with high probability).
- P. K. Agarwal, J. Matoušek and M. Sharir, "On range searching with semialgebraic sets. II", *SIAM Journal on Computing* 42(6) (2013), 2039–2062, [https://doi.org/10.1137/120890855](https://doi.org/10.1137/120890855) (introduction: summary of Chan's bounds with expected preprocessing time).
