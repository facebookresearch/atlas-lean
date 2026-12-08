# TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPT2||ΣC_i` belongs to NP](multiprocessor-task-open-shop-two-machin-10-2.md), and [SAT reduces to `OMPT2||ΣC_i`](sat-dec-poly-many-one-red-multiprocessor-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP, TOTAL COMPLETION TIME as a decision problem](multiprocessor-task-open-shop-two-machin-9.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPT2||ΣC_i` belongs to NP](multiprocessor-task-open-shop-two-machin-10-2.md)
- [SAT reduces to `OMPT2||ΣC_i`](sat-dec-poly-many-one-red-multiprocessor-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 11 (multiprocessor tasks: the MPT open-shop model).
- J. O. Achugbue and F. Y. Chin, "Scheduling the open shop to minimize mean flow time", SIAM Journal on Computing 11(4) (1982), 709-720, doi:10.1137/0211058.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", which lists `OMPT2||ΣC_i` as minimal NP-hard in the strong sense with the attribution to Achugbue and Chin (1982).
