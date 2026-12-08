# TWO-PROCESSOR NO-WAIT OPEN SHOP, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO-PROCESSOR NO-WAIT OPEN SHOP, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i` belongs to NP](two-processor-no-wait-open-shop-total-co-3-2.md), and [SAT reduces to NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i`](sat-dec-poly-many-one-red-two-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR NO-WAIT OPEN SHOP, TOTAL COMPLETION TIME as a decision problem](two-processor-no-wait-open-shop-total-co-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i` belongs to NP](two-processor-no-wait-open-shop-total-co-3-2.md)
- [SAT reduces to NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i`](sat-dec-poly-many-one-red-two-processor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. Kubiak, C. Sriskandarajah and K. Zaras, "A note on the complexity of openshop scheduling problems", INFOR 29 (1991), 284-294, doi:10.1080/03155986.1991.11732176 (abstract: "The problem of minimizing mean flow time in no-wait openshop ... [is] shown to be NP-hard"; the full text was not available); recorded as strongly NP-hard (a minimal NP-hard problem) in P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop problems with nowait" (University of Osnabrück, http://www.mathematik.uni-osnabrueck.de/research/OR/class/), problem `O2|no-wait|ΣC_i`, credited to Kubiak et al. (1991).
