# Structural variant discovery with conflict resolution

Discordant paired-end reads that map to many genomic locations are grouped into candidate structural-variant clusters; choosing which clusters to report is a parsimony problem (few variants, many explained reads) constrained by a conflict hypergraph that forbids more than two mutually incompatible variants at a locus of a diploid genome.

**Maximum parsimony structural variation with conflict resolution (MPSV-CR).**
In an [instance](../../../structural-variants-with-conflict-resolution/instance.md),
each of the $m$ reads and $n$ candidate clusters has a finite set of alignments.
A cluster [covers a read](../../../structural-variants-with-conflict-resolution/covers.md)
if their alignment sets intersect. In the simple conflict graph, adjacent clusters cannot
[share a haplotype](../../../structural-variants-with-conflict-resolution/haplotype-compatible.md).
For $p$ haplotypes, a selection of clusters is [satisfiable](../../../structural-variants-with-conflict-resolution/is-satisfiable.md)
exactly when it contains no [hyperedge](../../../structural-variants-with-conflict-resolution/conflict-hypergraph.md)
of $p+1$ pairwise conflicting clusters. An [optimal selection](../../../structural-variants-with-conflict-resolution/is-optimal.md)
minimises the [cost](../../../structural-variants-with-conflict-resolution/cost.md) among satisfiable
selections: $k$ per selected cluster and $l$ per uncovered read, for positive real weights $k,l$.

**Haplotypes.** Haploid satisfiable selections are exactly the
[independent sets](../../../structural-variants-with-conflict-resolution/is-satisfiable-one-iff.md).
A diploid genome's two haplotypes can accommodate [any pair of variants](../../../structural-variants-with-conflict-resolution/diploid-pair-compatible.md)
but [no triple of pairwise conflicting variants](../../../structural-variants-with-conflict-resolution/diploid-triple-not-compatible.md).

**Set cover.** With no hyperedges and $k<l$, the optimal selections are exactly the
[smallest covers of the coverable reads](../../../structural-variants-with-conflict-resolution/is-optimal-iff-of-hypergraph-eq-empty.md).
For $m'$ coverable reads, greedy set cover [covers them](../../../../../../ComputerScience/approximation-algorithms/greedy-set-cover/greedy-set-cover-covers.md)
within a [factor of $1+\ln m'$](../../../../../../ComputerScience/approximation-algorithms/greedy-set-cover/greedy-set-cover-approx-log.md)
of minimum size ($\ln 0=0$). With no hyperedges and $k\le l$, any approximation factor
$\rho\ge 1$ for cover size [also bounds the cost relative to the optimum](../../../structural-variants-with-conflict-resolution/cost-le-mul-of-covers-coverable.md).

**Encoding set cover.** For all positive real weights and integers $p\ge 1$ and $t\ge 0$,
a finite universe [has a cover by at most $t$ members of a finite family](../../../structural-variants-with-conflict-resolution/exists-cover-iff.md)
if and only if every element belongs to some member of that family and the corresponding
[conflict-free instance with $\lceil k/l\rceil$ reads per element](../../../structural-variants-with-conflict-resolution/set-cover-instance.md)
admits a satisfiable selection of cost at most $kt$.

**Wanted statements.** The first asserts [NP-hardness](../../../structural-variants-with-conflict-resolution/mpsvcr-dec-np-hard.md)
of the [threshold decision problem](../../../structural-variants-with-conflict-resolution/mpsvcr-dec.md)
for haploid and diploid genomes with any positive rational weights. The second rules out a
[polynomial-time $n^{1-\varepsilon}$-approximation](../../../structural-variants-with-conflict-resolution/haploid-not-approximable.md)
for haploid instances with $k=l=1$ and $n\ge 1$ for any constant $\varepsilon>0$ unless
$\mathrm{P}=\mathrm{NP}$.

- [Read-coverage guarantee of greedy maximal satisfiable cluster selection](read-coverage-guarantee-of-greedy-maximal-satisfiable-cluster-selection.md)

## Remarks

The source's claims beyond the statement above.

Hormozdiari et al. claim NP-hardness for every pair of positive real weights and, for haploid
MPSV-CR, no polynomial-time approximation within $n^{1-\varepsilon}$ for any constant
$\varepsilon>0$ unless $\mathrm{P}=\mathrm{NP}$ (Section 4.2.1 and Theorem 4.1) (not read; unverified).

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler, S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010) i350–i357, Section 4.1, Section 4.2, Section 4.2.1 and Theorem 4.1, <https://doi.org/10.1093/bioinformatics/btq216> (PMC2881400).
