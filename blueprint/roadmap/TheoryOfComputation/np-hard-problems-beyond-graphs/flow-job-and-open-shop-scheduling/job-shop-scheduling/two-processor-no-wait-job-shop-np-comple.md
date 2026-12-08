# TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING is NP-complete

The decision problem TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING belongs to NP](two-processor-no-wait-job-shop-mem-np.md), and [SAT reduces to TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING](sat-dec-poly-many-one-red-two-processor-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING as a decision problem](two-processor-no-wait-job-shop-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING belongs to NP](two-processor-no-wait-job-shop-mem-np.md)
- [SAT reduces to TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING](sat-dec-poly-many-one-red-two-processor-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242 (comment: "The analogous 'no-wait' versions of OPEN-SHOP SCHEDULING and JOB-SHOP SCHEDULING are NP-complete in the strong sense for `m = 2`"), with JOB-SHOP SCHEDULING [SS18].
- S. Sahni and Y. Cho, "Complexity of scheduling shops with no wait in process", Mathematics of Operations Research 4 (1979), 448-457, doi:10.1287/moor.4.4.448.
