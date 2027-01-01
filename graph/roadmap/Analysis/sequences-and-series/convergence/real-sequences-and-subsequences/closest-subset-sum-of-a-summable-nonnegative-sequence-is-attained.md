# Closest subset sum of a summable nonnegative sequence is attained

Let $(a_j)_{j \ge 1}$ be a sequence of nonnegative real numbers with $\sum_{j \ge 1} a_j < \infty$.
For every real number $t$, there exists a subset $E \subseteq \mathbb{Z}_{\ge 1}$ such that

$$
\left| \sum_{j \in E} a_j - t \right|
= \inf_{F \subseteq \mathbb{Z}_{\ge 1}} \left| \sum_{j \in F} a_j - t \right|,
$$

where the sum over the empty subset is $0$.

When every $a_j = 0$, every subset gives sum $0$ and the infimum $|t|$ is attained by
$E = \emptyset$.

## Depends on

None.

## Proof depends on

- [Subset sums of a summable nonnegative sequence form a closed set](subset-sums-of-a-summable-nonnegative-sequence-are-closed.md):
  the set $\Sigma$ of subset sums is closed and bounded in $[0, \sum_{j \ge 1} a_j]$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md):
  $\Sigma$ is compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md):
  applied to $x \mapsto |x - t|$ on the nonempty compact set $\Sigma$.

## Sources

- The statement and its proof are derived here.
