# INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING is NP-complete

The decision problem INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

The language uses indexed leaves and the [perfect phylogeny](../../../../Biology/phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-perfect-phylogeny.md) predicate, which accepts constant sites and edges without a site; the hardness references use one leaf per distinct haplotype and a site on every edge. Both formulations are equivalent to the four-gamete condition on the haplotype matrix (no two sites show all four gametes), so the cited hardness applies to this language.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING belongs to NP](incomplete-perfect-phylogeny-haplotyping-4-2.md), and [SAT reduces to INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING](sat-dec-poly-many-one-red-incomplete-per.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING as a decision problem](incomplete-perfect-phylogeny-haplotyping-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING belongs to NP](incomplete-perfect-phylogeny-haplotyping-4-2.md)
- [SAT reduces to INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING](sat-dec-poly-many-one-red-incomplete-per.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. Kimmel and R. Shamir, "The incomplete perfect phylogeny haplotype problem", Journal of Bioinformatics and Computational Biology 3 (2005), 359-384, doi:10.1142/S0219720005001090, Problem 2 (IPPH), Section 1 (the unrooted problem is NP-hard by Steel's result for partial binary characters) and Section 3, Theorems 1 and 2 (the rooted problem is NP-complete).
- M. A. Steel, "The complexity of reconstructing trees from qualitative characters and subtrees", Journal of Classification 9 (1992), 91-116, doi:10.1007/BF02618470.
