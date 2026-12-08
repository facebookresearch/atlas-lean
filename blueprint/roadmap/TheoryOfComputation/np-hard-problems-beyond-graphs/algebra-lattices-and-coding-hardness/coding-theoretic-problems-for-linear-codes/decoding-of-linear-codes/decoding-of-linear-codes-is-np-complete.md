# DECODING OF LINEAR CODES is NP-complete

The decision problem [DECODING OF LINEAR CODES](decoding-of-linear-codes-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DECODING OF LINEAR CODES belongs to NP](decoding-of-linear-codes-mem-np.md), and [SAT reduces to DECODING OF LINEAR CODES](sat-dec-poly-many-one-red-decoding-of-li.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Decoding Of Linear Codes Dec](decoding-of-linear-codes-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DECODING OF LINEAR CODES belongs to NP](decoding-of-linear-codes-mem-np.md)
- [SAT reduces to DECODING OF LINEAR CODES](sat-dec-poly-many-one-red-decoding-of-li.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS7] DECODING OF LINEAR CODES.
- E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg, "On the inherent intractability of certain coding problems", IEEE Transactions on Information Theory 24 (1978), 384-386, doi:10.1109/TIT.1978.1055873 (COSET WEIGHTS).
