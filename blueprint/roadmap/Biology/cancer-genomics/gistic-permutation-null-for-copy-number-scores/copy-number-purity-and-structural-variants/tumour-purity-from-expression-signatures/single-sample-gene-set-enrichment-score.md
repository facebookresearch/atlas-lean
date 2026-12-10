# Single-sample gene-set enrichment score

Let a sample be described by expression values $x_1, \dots, x_N$ on $N$ genes, and let $S \subseteq \{1, \dots, N\}$ be a gene signature with $|S| = n$ and complement $S^c$ of size $N - n$. Rank the genes by decreasing expression, so that $r(i) \in \{1, \dots, N\}$ is the rank of gene $i$, and for a position $k \in \{1, \dots, N\}$ define the two empirical distribution functions

$$F_S(k) = \frac{1}{n} \,\#\{ i \in S : r(i) \le k \}, \qquad F_{S^c}(k) = \frac{1}{N - n} \,\#\{ i \in S^c : r(i) \le k \}.$$

The **single-sample enrichment score** of $S$ in that sample is the integrated difference of the two distribution functions along the rank list,

$$\mathrm{ES}(S) = \sum_{k=1}^{N} \big( F_S(k) - F_{S^c}(k) \big).$$

## Remarks

The source's claims beyond the statement above. "By performing single-sample gene set-enrichment analysis (ssGSEA), we calculate stromal and immune scores to predict the level of infiltrating stromal and immune cells and these form the basis for the ESTIMATE score to infer tumour purity in tumour tissue" (K. Yoshihara et al., Nature Communications 4 (2013) 2612, Introduction, reference numbers omitted).

"For a given sample, gene expression values were rank-normalized and rank-ordered. The empirical cumulative distribution functions of the genes in the signature and the remaining genes were calculated. A statistic was calculated by an integration of the difference between the empirical cumulative distribution function, which is similar to the one used in gene set-enrichment analysis but based on absolute expression rather than differential expression" (Yoshihara et al., Methods, "ESTIMATE").

"We defined ssGSEA based on the signatures related to stromal tissue and immune cell infiltration as stromal and immune scores and combined the stromal and immune scores as the ‘ESTIMATE score’" (Yoshihara et al., Methods, "ESTIMATE").

"This procedure is similar to GSEA but the list is ranked by absolute expression (in one sample)." "Note that the exponent of this quantity (α) is set to ¼, and adds a modest weight to the rank. In the regular GSEA a similar enrichment score is used, but the weight is typically set to 1" (D. A. Barbie et al., Nature 462 (2009) 108–112, Methods, "Signature Projection Method", read in the author manuscript PMC2783335).

## Sources

- K. Yoshihara, M. Shahmoradgoli, E. Martínez et al., "Inferring tumour purity and stromal and immune cell admixture from expression data", Nature Communications 4 (2013), 2612, Methods ("ESTIMATE"), <https://doi.org/10.1038/ncomms3612>, PMCID PMC3826632.
- D. A. Barbie, P. Tamayo, J. S. Boehm et al., "Systematic RNA interference reveals that oncogenic KRAS-driven cancers require TBK1", Nature 462 (2009), 108–112 (single-sample enrichment statistic), <https://doi.org/10.1038/nature08460>.
