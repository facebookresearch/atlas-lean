# Frank's weighted matroid intersection algorithm

Frank's weight-splitting algorithm finds, for two matroids on the same ground set given by independence oracles and arbitrary real weights, a maximum-weight common independent set of every cardinality, using a number of oracle calls and arithmetic operations polynomial in the size of the ground set.

**Theorem (Frank, 1981).** Let $M_1 = (S, \mathcal{I}_1)$ and $M_2 = (S, \mathcal{I}_2)$ be matroids on a common finite ground set $S$ with $n = |S|$, each given by an oracle answering whether a set is independent, and let $w \colon S \to \mathbb{R}$ be a weight function; write $w(I) = \sum_{e \in I} w(e)$. Let $r$ be the largest cardinality of a set in $\mathcal{I}_1 \cap \mathcal{I}_2$. There is a deterministic algorithm that computes common independent sets $I_0, I_1, \dots, I_r \in \mathcal{I}_1 \cap \mathcal{I}_2$ with $|I_k| = k$ and

$$
w(I_k) = \max\{ w(I) : I \in \mathcal{I}_1 \cap \mathcal{I}_2,\ |I| = k \} \qquad (0 \le k \le r),
$$

and hence a common independent set of maximum weight (one of the $I_k$). The numbers of oracle calls and of additions, subtractions and comparisons of weights it performs are bounded by a polynomial in $n$ that does not depend on $w$; it uses no other operations on the weights.

## Expansion

The algorithm maintains a common independent set $I$ with $|I| = k$ and a *weight splitting* $w = w_1 + w_2$ such that $I$ is a maximum-$w_1$-weight independent set of size $k$ in $M_1$ and a maximum-$w_2$-weight independent set of size $k$ in $M_2$; by the optimality criterion for bases of the rank-$k$ truncation of each matroid this certifies that $I$ maximizes $w$ among common independent sets of size $k$. Elements that can be added are used only in this augmentation step: to pass from $k$ to $k+1$, it considers the exchange graph of $I$ restricted to arcs that keep both optimality conditions tight (exchanges of equal $w_1$- or $w_2$-weight) and searches for a shortest augmenting path from elements that can be added in $M_1$ with maximum $w_1$-weight to elements that can be added in $M_2$ with maximum $w_2$-weight. If no such path exists, it shifts weight between $w_1$ and $w_2$ by the largest amount preserving both conditions, which strictly enlarges the reachable set, so after at most $n$ shifts a path appears or no further shift is possible, and augmenting along a shortest one keeps $I$ common independent and both optimality conditions valid. If even after maximal shifting no path exists, $k = r$.

A formalization needs the exchange graph and the shortest augmenting path lemma for matroid intersection, the characterization of maximum-weight bases of fixed size by the greedy algorithm, and the weight-splitting invariant with its update rule.

Key unstated prerequisites needed before this node is ready for formalization:

- Exchange graph of a common independent set and the lemma that augmenting along a shortest (shortcut-free) path yields a common independent set.
- Optimality criterion for a single matroid at fixed cardinality: an independent set $I$ of size $k$ has maximum weight among independent sets of size $k$ if and only if no single exchange $I - x + y$ that is independent increases its weight (this is the basis-exchange criterion in the rank-$k$ truncation; additions play no role here, since a set of size $k$ remains optimal among size-$k$ sets even if a positive-weight element could be added). Addable elements of maximum weight are used only to start augmenting paths from $k$ to $k + 1$.
- Weight-splitting invariant: a set optimal for $w_1$ in $M_1$ and for $w_2$ in $M_2$ at cardinality $k$ is optimal for $w_1 + w_2$ among common independent sets of size $k$.
- Edmonds' matroid intersection theorem, used to recognize $k = r$ when no augmenting path exists.

## Depends on

- [Value and independence oracle models](../submodular-maximization-and-oracle-complexity/value-and-independence-oracle-models.md)

## Proof depends on

- [Value and independence oracle models](../submodular-maximization-and-oracle-complexity/value-and-independence-oracle-models.md)
- [Matroid intersection by augmenting paths](../matroid-intersection-by-augmenting-paths.md)
- [Edmonds' matroid intersection theorem](../../../Combinatorics/matroid-theory/matroid-intersection-theorem/edmonds-matroid-intersection.md)

## Sources

- A. Frank, "A weighted matroid intersection algorithm", Journal of Algorithms 2(4) (1981), 328–336, [https://doi.org/10.1016/0196-6774(81)90032-8](https://doi.org/10.1016/0196-6774(81)90032-8) (main theorem, the weight-splitting algorithm computing maximum-weight common independent sets of every cardinality, stated in the introduction and proved in the body).
