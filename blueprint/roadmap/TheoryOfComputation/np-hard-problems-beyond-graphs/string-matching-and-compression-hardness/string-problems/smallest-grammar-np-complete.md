# SMALLEST GRAMMAR is NP-complete

The decision problem SMALLEST GRAMMAR belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SMALLEST GRAMMAR belongs to NP](smallest-grammar-mem-np.md), and [SAT reduces to SMALLEST GRAMMAR](sat-dec-poly-many-one-red-smallest-gramm.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Smallest Grammar Dec](smallest-grammar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SMALLEST GRAMMAR belongs to NP](smallest-grammar-mem-np.md)
- [SAT reduces to SMALLEST GRAMMAR](sat-dec-poly-many-one-red-smallest-gramm.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai, and A. Shelat, "The smallest grammar problem", IEEE Transactions on Information Theory 51 (2005), 2554-2576, doi:10.1109/TIT.2005.850116, Sections I, IV-A and V-A.
- J. A. Storer and T. G. Szymanski, "Data compression via textual substitution", Journal of the ACM 29 (1982), 928-951, doi:10.1145/322344.322346.
