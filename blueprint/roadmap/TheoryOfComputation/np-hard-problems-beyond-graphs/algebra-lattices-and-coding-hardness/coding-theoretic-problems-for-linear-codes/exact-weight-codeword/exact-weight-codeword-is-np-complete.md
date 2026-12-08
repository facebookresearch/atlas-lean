# EXACT-WEIGHT CODEWORD is NP-complete

The decision problem [EXACT-WEIGHT CODEWORD](exact-weight-codeword-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXACT-WEIGHT CODEWORD belongs to NP](exact-weight-codeword-mem-np.md), and [SAT reduces to EXACT-WEIGHT CODEWORD](sat-dec-poly-many-one-red-exact-weight-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Exact Weight Codeword Dec](exact-weight-codeword-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXACT-WEIGHT CODEWORD belongs to NP](exact-weight-codeword-mem-np.md)
- [SAT reduces to EXACT-WEIGHT CODEWORD](sat-dec-poly-many-one-red-exact-weight-c.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS7] DECODING OF LINEAR CODES (comment: the variant asking for exactly `K` 1's is NP-complete, even for fixed `y = (0, ..., 0)`).
- E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg, "On the inherent intractability of certain coding problems", IEEE Transactions on Information Theory 24 (1978), 384-386, doi:10.1109/TIT.1978.1055873.
