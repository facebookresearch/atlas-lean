# LEAF POWER RECOGNITION is NP-complete

The decision problem LEAF POWER RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LEAF POWER RECOGNITION belongs to NP](part-01/leaf-power-recognition-mem-np.md), and [SAT reduces to LEAF POWER RECOGNITION](part-01/sat-dec-poly-many-one-red-leaf-power-rec.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Leaf Power Recognition Dec](leaf-power-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LEAF POWER RECOGNITION belongs to NP](part-01/leaf-power-recognition-mem-np.md)
- [SAT reduces to LEAF POWER RECOGNITION](part-01/sat-dec-poly-many-one-red-leaf-power-rec.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Dupré la Tour, M. Lafond and N. Ndiaye, "Recognizing leaf powers and pairwise compatibility graphs is NP-complete", Proceedings of the 2026 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2026), 6166-6183, doi:10.1137/1.9781611978971.219 (arXiv:2510.19763; Section 2: the definition of leaf powers used below; Corollary 1.2: "Recognition of leaf powers" is NP-complete).
- ISGCI (https://www.graphclasses.org/classes/gc_649.html), class leaf power, problem "Recognition": NP-complete.
