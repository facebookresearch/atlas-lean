# Pagh–Pagh–Ružić: linear probing with 5-wise independence

Pagh, Pagh and Ružić proved that linear probing with a 5-wise independent hash function and load factor bounded away from one takes constant expected time per operation on every key set, the first such guarantee for a hash family of constant independence.

**Theorem (Pagh–Pagh–Ružić, 2009).** Let $0 < \alpha < 1$ be a constant. Consider a linear probing hash table with $m$ cells storing a set $S$ of at most $\alpha m$ keys from a universe $U$, where the hash function $h : U \to \{0, \dots, m-1\}$ is drawn from a $5$-wise independent family. Then for every fixed set $S$ and every key $x \in U$, the expected number of probes of an insertion, deletion or successful or unsuccessful search for $x$ is $O(1)$, with the constant depending only on $\alpha$.

## Expansion

The cost of an operation is bounded by the length of the run of occupied cells containing $h(x)$. Such a run of length at least $\ell$ forces some aligned interval of length about $\ell$ around $h(x)$ to receive at least its expected number of keys plus a constant fraction more; with $5$-wise independence one bounds the probability of this event by a fourth-moment inequality on the number of keys hashed to the interval, conditioned on the hash value of $x$, giving a tail of order $\ell^{-2}$, which sums to a constant expected cost.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear probing, its probe sequence and the relation between operation cost and run lengths.
- $k$-wise independent hash families and fourth-moment tail bounds for sums of $4$-wise independent indicators.
- Dyadic interval decompositions of the hash table.

## Depends on

- [Linear-probing probe sequence](open-addressing/linear-probe.md)

## Proof depends on

- [Linear-probing probe sequence](open-addressing/linear-probe.md)

## Sources

- A. Pagh, R. Pagh and M. Ružić, “Linear Probing with Constant Independence”, *SIAM Journal on Computing* 39(3) (2009), 1107–1120, [doi:10.1137/070702278](https://doi.org/10.1137/070702278) (main theorem, stated in Section 1).
