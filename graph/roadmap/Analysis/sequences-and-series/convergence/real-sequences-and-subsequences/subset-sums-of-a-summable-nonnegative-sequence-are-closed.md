# Subset sums of a summable nonnegative sequence form a closed set

Let $(a_j)_{j \ge 1}$ be a sequence of nonnegative real numbers with $S = \sum_{j \ge 1} a_j < \infty$,
and let

$$
\Sigma = \left\{ \sum_{j \in E} a_j : E \subseteq \mathbb{Z}_{\ge 1} \right\}
$$

be the set of its subset sums, where the empty subset gives $0$. Then $\Sigma$ is a closed subset
of $[0, S]$, and hence compact.

When $S = 0$, every term $a_j$ vanishes and $\Sigma = \{0\}$, which is closed in $[0, 0]$.

## Depends on

None.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md):
  $\Sigma$ is compact once it is closed in $[0, S]$.
- Diagonal extraction of a pointwise convergent subsequence of $\{0, 1\}$-valued indicator
  sequences, together with the tail bound $\sum_{j > N} a_j \to 0$ (plain text).

## Sources

- The statement and its proof are derived here.
