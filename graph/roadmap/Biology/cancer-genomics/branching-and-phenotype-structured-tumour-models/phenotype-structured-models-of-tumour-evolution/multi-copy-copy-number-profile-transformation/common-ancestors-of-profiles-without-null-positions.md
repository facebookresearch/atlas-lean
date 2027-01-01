# Cheapest common ancestors of copy-number profiles with the same null positions

Let $d(u, v)$ be the [transformation distance](../part-02/distance.md) of profiles $u, v \in \mathbb{N}^n$ for the
[cost function mdc](../part-02/mdc.md): the least number of events that turn $u$ into $v$, where an event adds $1$ to, or subtracts $1$ from, all positive entries
in an interval of positions, and an entry $0$ stays $0$. For $u, v \in \mathbb{N}^n$ let

$$
m(u, v) = \min_{c \in \mathbb{N}^n} \bigl(d(c, u) + d(c, v)\bigr) .
$$

1. If $u$ and $v$ have [no null positions](../part-02/no-null-position.md), then $m(u, v) = d(u, v)$, which is attained for $c = u$ and for $c = v$.
2. For all $u, v \in \mathbb{N}^n$, let $u'$ and $v'$ be obtained from $u$ and $v$ by deleting the positions $i$ with $u_i = v_i = 0$. Then
   $m(u, v) = m(u', v')$.

In case 1, with $w = v - u$ and $w_0 = w_{n+1} = 0$,

$$
d(u, v) = \frac{1}{2} \sum_{i=0}^{n} |w_{i+1} - w_i| .
$$

So if $u$ and $v$ have the same null positions, then $m(u, v)$ is computed by this formula for $u'$ and $v'$, with $O(n)$ additions, subtractions and comparisons.

## Expansion

The [decomposition of an integer vector into the least number of signed intervals](../../../../../Combinatorics/elementary-enumeration/least-signed-interval-decomposition-of-an-integer-vector.md) and the [formula for the distance](mdc-distance-without-null-positions.md) have pages of their own. A good expansion studies profiles with a position that is null in exactly one of them.

## Depends on

- [Transformation distance](../part-02/distance.md)
- [The MEDICC cost function](../part-02/mdc.md)
- [Applying an event](../part-02/apply.md)
- [Profiles without null positions](../part-02/no-null-position.md)

## Proof depends on

- [The MEDICC distance between profiles without null positions](mdc-distance-without-null-positions.md), for item 1 and the formula
- [Monotonicity under deleting a position](../part-02/distance-remove-nth-le.md), for the lower bound in item 2
- [Zero absorption](../part-02/apply-seq-eq-zero.md), for the upper bound in item 2

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889), sections "Preliminary notions" and "Minimum cost transformations", for the model, as background.
- The result is derived here.
