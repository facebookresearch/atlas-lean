# Single-sample gene-set enrichment score

Let a sample be described by expression values $x_1, \dots, x_N$ on $N$ genes, and let $S \subseteq \{1, \dots, N\}$ be a gene signature with $|S| = n$ and complement $S^c$ of size $N - n$. Rank the genes by decreasing expression, so that $r(i) \in \{1, \dots, N\}$ is the rank of gene $i$, and for a position $k \in \{1, \dots, N\}$ define the two empirical distribution functions

$$F_S(k) = \frac{1}{n} \,\#\{ i \in S : r(i) \le k \}, \qquad F_{S^c}(k) = \frac{1}{N - n} \,\#\{ i \in S^c : r(i) \le k \}.$$

The **single-sample enrichment score** of $S$ in that sample is the integrated difference of the two distribution functions along the rank list,

$$\mathrm{ES}(S) = \sum_{k=1}^{N} \big( F_S(k) - F_{S^c}(k) \big).$$

## Remarks

The source's claims beyond the statement above. Single-sample gene set-enrichment analysis (ssGSEA) yields stromal and immune scores that predict how far stromal and immune cells infiltrate, and these scores underlie the ESTIMATE score, from which the purity of tumour tissue is inferred (K. Yoshihara et al., Nature Communications 4 (2013) 2612, Introduction, reference numbers omitted).

In each sample, the gene expression values are rank-normalized and put in rank order; the empirical cumulative distribution functions are computed for the signature genes and for the other genes; and the statistic integrates how these two empirical cumulative distribution functions differ, much as in gene set-enrichment analysis, but using absolute expression in place of differential expression (Yoshihara et al., Methods, "ESTIMATE").

The stromal and immune scores are the ssGSEA scores of the signatures for stromal tissue and for immune-cell infiltration, and their combination is the ESTIMATE score (Yoshihara et al., Methods, "ESTIMATE").

The procedure resembles GSEA, except that the list is ordered by absolute expression within one sample; the exponent α of this quantity equals ¼, which weights the rank modestly, whereas regular GSEA uses an analogous enrichment score with a weight that is usually 1 (D. A. Barbie et al., Nature 462 (2009) 108–112, Methods, "Signature Projection Method", read in the author manuscript PMC2783335).

## Sources

- K. Yoshihara, M. Shahmoradgoli, E. Martínez et al., "Inferring tumour purity and stromal and immune cell admixture from expression data", Nature Communications 4 (2013), 2612, Methods ("ESTIMATE"), <https://doi.org/10.1038/ncomms3612>, PMCID PMC3826632.
- D. A. Barbie, P. Tamayo, J. S. Boehm et al., "Systematic RNA interference reveals that oncogenic KRAS-driven cancers require TBK1", Nature 462 (2009), 108–112 (single-sample enrichment statistic), <https://doi.org/10.1038/nature08460>.
