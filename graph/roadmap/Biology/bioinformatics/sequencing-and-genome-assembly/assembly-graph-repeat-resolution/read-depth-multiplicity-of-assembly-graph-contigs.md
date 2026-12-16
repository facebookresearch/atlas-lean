# Read-depth multiplicity of assembly-graph contigs

**Setting.** A haploid genome made of one circular replicon of length $G$, present once per cell, is sequenced by $N$ reads of length $L \le G$ whose start positions are independent and uniform on the $G$ positions, at expected per-base depth $D = NL/G$. In the assembly graph, a contig $x$ whose sequence occurs $k_x \ge 1$ times in the genome collapses those copies, and every read from any copy maps to it: the read depth of a base of $x$ is the sum of the depths of its $k_x$ genome positions. Let $d_x$ be the median read depth along $x$ (for an even number of bases, the mean of the two middle depths).

**Proposition.** The expected depth of each base of $x$ is $k_xD$. Consider any sequence of such experiments with $k_x$ fixed and let $\hat D$ be any statistic of the read starts in each experiment. Take $a/0=0$ and $\operatorname{round}(a)=\lfloor a+1/2\rfloor$. If $\hat D/D\to1$ and $d_x/D-k_x\to0$ in probability along that sequence, then the probability that $\operatorname{round}(d_x/\hat D)=k_x$ tends to $1$.

**The median baseline is a heuristic.** The source takes $\hat D$ to be the median depth per base over the whole assembly. That median estimates $D$ only when single-copy sequence makes up more than half of the assembled positions: if more than half of them belong to contigs that collapse two copies, the median approaches $2D$ and a two-copy contig is estimated as single-copy. The source accordingly treats depth as an indicator of multiplicity, combined with graph structure, not as a stand-alone estimate.

**Caveat (copy number).** If a replicon is present at $n$ copies per cell, all its contigs have depth near $n k_x D$, so depth alone identifies only the product $n k_x$; a contig of depth $2D$ may be a two-copy chromosomal repeat or a single-copy contig on a two-copy plasmid.

## Depends on

- [Depth of coverage of a base](../../coverage-error-and-sampling-models-of-sequencing/lander-waterman-coverage-model/depth.md)

## Expansion

*The source's procedure* (Design and implementation, "Multiplicity" and "Bridges"). To resolve the copy-number ambiguity the source combines depth with graph structure: repeat contigs usually have several connections at each end, single-copy contigs at most one. It seeds multiplicity $1$ on contigs near the median depth with at most one connection per end, then propagates multiplicities greedily wherever depth and connections agree. The resulting single-copy contigs are the anchors that paired-end and long-read bridges connect.

## Sources

- R. R. Wick, L. M. Judd, C. L. Gorrie and K. E. Holt, *Unicycler: Resolving bacterial genome assemblies from short and long sequencing reads*, PLoS Comput. Biol. 13 (2017), e1005595. <https://doi.org/10.1371/journal.pcbi.1005595> (PMCID: PMC5481147). Design and implementation, "Multiplicity".
- E. S. Lander and M. S. Waterman, *Genomic mapping by fingerprinting random clones: a mathematical analysis*, Genomics 2 (1988), 231–239, §2, p. 232. <https://doi.org/10.1016/0888-7543(88)90007-9>
- [`round_medianContigDepth_div_eq_multiplicity`](https://github.com/facebookresearch/atlas-lean/blob/8891e1114463720420d60729af2ab0d6a786688d/CSLibExt/Bioinformatics/Assembly/ReadDepthMultiplicity.lean#L248-L283), for the exact model and the limit.
