# B-CHROMATIC NUMBER is NP-complete

The B-CHROMATIC NUMBER decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [B-CHROMATIC NUMBER belongs to NP](b-chromatic-number-mem-np.md), and [SAT reduces to B-CHROMATIC NUMBER](sat-dec-poly-many-one-red-b-chromatic-nu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [B-CHROMATIC NUMBER as a decision problem](b-chromatic-number-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [B-CHROMATIC NUMBER belongs to NP](b-chromatic-number-mem-np.md)
- [SAT reduces to B-CHROMATIC NUMBER](sat-dec-poly-many-one-red-b-chromatic-nu.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. W. Irving and D. F. Manlove, "The b-chromatic number of a graph", Discrete Applied Mathematics 91 (1999), 127-141, doi:10.1016/S0166-218X(98)00146-2 (Theorem 3.3).
