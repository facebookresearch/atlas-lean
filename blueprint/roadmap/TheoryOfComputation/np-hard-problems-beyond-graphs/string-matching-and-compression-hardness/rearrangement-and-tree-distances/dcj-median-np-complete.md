# DCJ MEDIAN is NP-complete

The decision problem DCJ MEDIAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DCJ MEDIAN for multichromosomal genomes belongs to NP](dcj-median-mem-np.md), and [SAT reduces to DCJ MEDIAN for multichromosomal genomes](sat-dec-poly-many-one-red-dcj-median.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Dcj Median Dec](dcj-median-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DCJ MEDIAN for multichromosomal genomes belongs to NP](dcj-median-mem-np.md)
- [SAT reduces to DCJ MEDIAN for multichromosomal genomes](sat-dec-poly-many-one-red-dcj-median.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. Tannier, C. Zheng and D. Sankoff, "Multichromosomal median and halving problems under different genomic distances", BMC Bioinformatics 10 (2009), 120, doi:10.1186/1471-2105-10-120 (Theorem 5: "The DCJ median problem for multichromosomal genomes is NP-hard, even for circular genomes").
