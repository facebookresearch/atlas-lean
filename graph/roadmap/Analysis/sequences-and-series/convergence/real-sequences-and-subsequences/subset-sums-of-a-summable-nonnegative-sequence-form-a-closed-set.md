# The subset sums of a summable nonnegative sequence form a closed set

Let $(a_j)_{j\ge1}$ be real numbers with $a_j\ge0$ and $\sum_ja_j<\infty$, and let $\Sigma=\{\sum_{j\in E}a_j:E\subseteq\{1,2,\dots\}\}$, the set of its subset sums (the empty set giving $0$). Then $\Sigma$ is a closed subset of $[0,\sum_ja_j]$. Consequently, for every real $t$ the infimum $\inf_{E}\bigl|\sum_{j\in E}a_j-t\bigr|$ over all subsets $E$ is attained.

## Depends on

- Summable sequences of nonnegative reals (plain text).

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): $\Sigma$ is compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): for $x\mapsto|x-t|$ on $\Sigma$.
- Diagonal extraction of a pointwise convergent subsequence of indicator functions, and the tail bound $\sum_{j>N}a_j\to0$ (plain text).

## Expansion

- Formalize the closedness of the set of subset sums of a summable nonnegative sequence.

## Sources

- The result is derived here.
