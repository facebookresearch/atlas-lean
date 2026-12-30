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

A good expansion adds a page for the decomposition of an integer vector into the least number of signed intervals, and studies profiles with a position that
is null in exactly one of them.

## Depends on

- [Transformation distance](../part-02/distance.md)
- [The MEDICC cost function](../part-02/mdc.md)
- [Applying an event](../part-02/apply.md)
- [Profiles without null positions](../part-02/no-null-position.md)

## Proof depends on

None.

## Sources

- The result is derived here.
