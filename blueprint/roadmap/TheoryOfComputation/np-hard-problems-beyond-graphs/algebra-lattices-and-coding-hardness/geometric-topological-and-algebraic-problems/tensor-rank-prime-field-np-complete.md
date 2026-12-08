# TENSOR RANK OVER GF(p) is NP-complete

For every fixed prime $p$, the decision problem TENSOR RANK OVER GF(p) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TENSOR RANK over the prime field `ZMod p` belongs to NP, for every prime `p`](tensor-rank-prime-field-mem-np.md), and [SAT reduces to TENSOR RANK over the prime field `ZMod p`, for every prime `p`](sat-dec-poly-many-one-red-tensor-rank-pr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Tensor Rank Prime Field Dec](tensor-rank-prime-field-dec.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TENSOR RANK over the prime field `ZMod p` belongs to NP, for every prime `p`](tensor-rank-prime-field-mem-np.md)
- [SAT reduces to TENSOR RANK over the prime field `ZMod p`, for every prime `p`](sat-dec-poly-many-one-red-tensor-rank-pr.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Håstad, "Tensor rank is NP-complete", Journal of Algorithms 11(4) (1990), 644-654, doi:10.1016/0196-6774(90)90014-6 (the rank of a three-dimensional tensor over any finite field is NP-complete to decide; over the rationals it is NP-hard).
- C. J. Hillar and L.-H. Lim, "Most tensor problems are NP-hard", Journal of the ACM 60(6) (2013), 1-39, doi:10.1145/2512329, Section 8 ("tensor rank is NP-hard over Q and NP-complete over finite fields" [Håstad 1990]).
