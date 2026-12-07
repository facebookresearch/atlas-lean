# Minimum number of distinct distances

Let $P$ be a set of $n$ distinct points of Euclidean $\mathbb R^d$, with $n\ge 0$ and $d\ge 1$. In the convention of TOPP 39, put

$$
g_d(P)=\#\{\|u-v\|_2:u,v\in P\},\qquad g_d(n)=\min_{|P|=n}g_d(P).
$$

The question asks for upper and lower bounds on $g_d(n)$, particularly when $d=2$ or $d=3$.

## Depends on

- [Distance set of a finite point set](../../../part-01/distinct-and-unit-distances/distance-set.md).
- [Minimum number of distinct distances](../../../part-01/distinct-and-unit-distances/minimal-distinct-distances.md): the extremum over sets of a prescribed size.

## Proof depends on

The question does not assume any particular bound.

## Expansion

The set in $g_d(P)$ includes zero: for a nonempty $P$, its cardinality is one larger than the count restricted to distinct sites. Keep the same convention when comparing bounds.

## Remarks

For planar sets, Guth and Katz prove a lower bound $c n/\log n$ for some $c>0$ and sufficiently large $n$. This is a lower bound on the number of distance values, not on the number of pairs realizing distance one.

## Sources

- [The Open Problems Project, problem 39](https://topp.openproblem.net/p39), Statement.
- L. Guth and N. H. Katz, “On the Erdős distinct distances problem in the plane,” *Annals of Mathematics* 181 (2015), 155–190, Abstract, <https://doi.org/10.4007/annals.2015.181.1.2>.
