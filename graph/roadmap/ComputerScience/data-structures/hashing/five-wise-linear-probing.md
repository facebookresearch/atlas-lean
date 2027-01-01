# Pagh–Pagh–Ružić: linear probing with 5-wise independence

Pagh, Pagh and Ružić proved that linear probing with a 5-wise independent hash function and load factor bounded away from one takes constant expected time per operation on every key set, the first such guarantee for a hash family of constant independence.

**Theorem (Pagh–Pagh–Ružić, 2009).** Let $0 < \alpha < 1$ be a constant. Consider a linear probing hash table with $m$ cells storing a set $S$ of at most $\alpha m$ keys from a universe $U$, where the hash function $h : U \to \{0, \dots, m-1\}$ is drawn from a $5$-wise independent family. Then for every fixed set $S$ and every key $x \in U$, the expected number of probes of an insertion, deletion or successful or unsuccessful search for $x$ is $O(1)$, with the constant depending only on $\alpha$.

## Expansion

The cost of an operation is bounded by one plus the length of the occupied run at $h(x)$ (zero run length for an empty home cell). Group the actual length $L$ of this run by dyadic scales $s \le L < 2s$. The $L$ keys stored in the run all hash into it. Cover the run by consecutive aligned blocks whose length is a power of two and a sufficiently small constant times $s$, depending on $\alpha$ (with wraparound; if the block length does not divide $m$, let the last block overlap the first). Together the blocks exceed the run by at most a few block lengths, so one of them receives at least $(1 + \alpha)/2$ times its length in keys, while the expected number is at most $\alpha$ times its length; only $O_\alpha(1)$ blocks near $h(x)$ can be this one. Condition on the hash value of $x$ and leave $x$ itself out of the count. The hash values of the other keys are then $4$-wise independent, and for large $s$ the excess over the mean is still $\Omega_\alpha(s)$, so a fourth-moment inequality on the number of keys hashed to a block bounds the probability of this event by $O_\alpha(s^{-2})$. Bounded $s$ need no estimate. The sum over the dyadic $s > \ell/2$ gives $\Pr[L \ge \ell] = O_\alpha(\ell^{-2})$, a tail that sums to a constant expected cost. The scale has to be that of the actual length: a run of length at least $\ell$ need not make any interval of length about $\ell$ around $h(x)$ dense, for example when all keys of a much longer run hash to its first cell and $h(x)$ lies in its middle.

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
