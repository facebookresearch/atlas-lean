# Extraction from multi-opening Merkle commitments

For each nonnegative integer security parameter $s$, let $H_s$ be a [keyed hash function](../../security-games/collision-resistant-and-target-collision-resista/hash-family.md) with keys in $K_s$ that maps pairs of node values in a set $D_s$ with decidable equality to $D_s$, where $D_s$ is nonempty, and let $d_s \in D_s$ be a default value. Let $N(s) = \mathrm{size}(s)$ and $Q(s) = \mathrm{queries}(s)$ for two polynomials $\mathrm{size}$ and $\mathrm{queries}$ with natural-number coefficients, so that tables have exactly $N(s)$ entries.

A prover is given by a probability mass function on a nonempty set $R_s$ of random tapes and, for every key $k$ and tape $\rho$, an output $\mathrm{run}_s(k, \rho)$ made of a root $r \in D_s$ and a list of at most $Q(s)$ openings $(i, v, \pi)$, each a position $i < N(s)$, a leaf value $v \in D_s$ and an authentication path $\pi$. An opening is *accepted* when the [Merkle verifier](../merkle-trees/verify.md) for $N(s)$ leaves, with node hash $H_s(k, \cdot)$, accepts it against $r$. From such an output:

- the [*extracted table*](extract-table.md) $T$ takes at each position $i$ the value of the first accepted opening at $i$ in the list, and $d_s$ when there is none;
- the [*reduction*](reduction.md) is the [collision](../../security-games/collision-resistant-and-target-collision-resista/is-collision.md) finder that runs the prover with the same key and tape, looks for two accepted openings at the same position with different values, and applies the Merkle collision extractor to the first such pair, which gives its [collision candidate](collision-candidate.md); when there is no such pair, the candidate is a pair of equal inputs.

Suppose that $H$ is [collision resistant](../../security-games/collision-resistant-and-target-collision-resista/collision-resistant.md) relative to a class of admissible families of [collision finders](../../security-games/collision-resistant-and-target-collision-resista/collision-finder.md), and that the family of reductions is admissible. Then:

1. for every $s$, key $k$ and tape $\rho$, either the extracted table agrees with every accepted opening, $T(i) = v$ for each accepted $(i, v, \pi)$ in the list, or the reduction outputs a collision of $H_s(k, \cdot)$;
2. for every $s$, the [failure probability](failure-advantage.md), the probability over a key drawn by the key generation of $H_s$ and an independent tape $\rho$ that some accepted opening disagrees with the extracted table, is at most the [collision-finding advantage](../../security-games/collision-resistant-and-target-collision-resista/coll-advantage.md) of the reduction against $H_s$;
3. this failure probability is [negligible](../../security-games/asymptotic-security/negligible-adv.md) in $s$.

The admissible class is a given predicate on families of collision finders. The bound $Q(s)$ limits the number of openings; it does not imply admissibility or a running-time bound. The table agrees with accepted entries in the supplied transcript, not with all entries of an underlying committed table. It need not have the claimed root. Several runs are covered only when their openings are included in the single transcript with a common root and the resulting reduction is admissible.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 8.9, Theorem 8.8 (position binding and its collision reduction). The multi-opening consistency and transcript extraction formulation above is a consequence of position binding, derived here.
- J. Kilian, "A Note on Efficient Zero-Knowledge Proofs and Arguments", Proceedings of the 24th Annual ACM Symposium on Theory of Computing (STOC), 1992.
