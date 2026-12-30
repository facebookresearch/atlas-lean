# Exact sampling of the mutation line count from infinity

Fix real $\theta>0$ and $t>0$. For each integer $j\ge0$, let $q_j^\theta(t)$
be the [entrance probability](transition-probabilities-q-theta-n-t-of-the-non.md)
of $j$ lines at time $t$ in the pure-death chain with rates $k(k+\theta-1)/2$
from $k$ to $k-1$ for $k\ge1$ and absorbing state zero. Write $S_K(j)$ for
the sum through index $K\ge j$ of its alternating series, starting at index
$j$ and including the constant term when $j=0$.

Let $e_j$ be the least even integer at least as large as the
[first strict decrease offset](line-of-descent-series-cutoffs.md) $C_j$.
For integers $m,r\ge0$ put

$$
L_{m,r}=\sum_{j=0}^m S_{j+e_j+2r+1}(j),\qquad
H_{m,r}=\sum_{j=0}^m S_{j+e_j+2r}(j).
$$

Draw a single $U$ uniformly on $(0,1)$. Start with $m=r=0$ and use exact
real arithmetic and comparisons:

- If $U<L_{m,r}$, return $m$.
- If $U>H_{m,r}$, advance to $m+1$ and reset $r$ to zero.
- Otherwise keep $m$ and increase $r$ by one.

Repeat until a value is returned, using the same $U$ throughout. This rule
uses only finitely many series terms almost surely, including the searches
for the offsets. Its probability of returning $m$ is $q_m^\theta(t)$ for
every $m\ge0$.

## Depends on

- [Entrance series for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Decreasing tails of the line-of-descent series](line-of-descent-series-cutoffs.md)

## Proof depends on

- [Alternating-series bounds for the line-of-descent probabilities](alternating-series-bounds-for-q-n-t.md)

## Expansion

The two termination questions are whether refinement resolves a comparison
at a fixed $m$ and whether a finite $m$ is accepted. Equality with a cumulative
probability belongs to the exceptional set for the first question.

## Sources

The sampling rule, its termination and its output law are derived here from
the [alternating-series bounds](alternating-series-bounds-for-q-n-t.md) and
the [entrance law](transition-probabilities-q-theta-n-t-of-the-non.md).
