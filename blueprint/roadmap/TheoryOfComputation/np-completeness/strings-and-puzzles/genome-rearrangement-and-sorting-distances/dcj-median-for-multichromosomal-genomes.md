# DCJ MEDIAN for multichromosomal genomes is NP-complete

The decision problem [DCJ MEDIAN for multichromosomal genomes](dcj-median-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DCJ MEDIAN for multichromosomal genomes belongs to NP](dcj-median-mem-np.md), and [SAT reduces to DCJ MEDIAN for multichromosomal genomes](sat-dec-poly-many-one-red-dcj-median.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Dcj Median Dec](dcj-median-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DCJ MEDIAN for multichromosomal genomes belongs to NP](dcj-median-mem-np.md)
- [SAT reduces to DCJ MEDIAN for multichromosomal genomes](sat-dec-poly-many-one-red-dcj-median.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Tannier, Zheng and Sankoff (2009), Theorem 5.
