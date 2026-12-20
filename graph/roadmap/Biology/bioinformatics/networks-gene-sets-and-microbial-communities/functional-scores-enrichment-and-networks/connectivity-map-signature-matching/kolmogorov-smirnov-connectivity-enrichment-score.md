# Kolmogorov–Smirnov connectivity enrichment score

**Setting.** A drug profile ranks $r$ genes, $1$ (most up-regulated) to $r$. A query signature is a set of $s$ genes from this ranking; sort them by their rank in the drug profile and let $V(j)$, $1 \le V(1) < \dots < V(s) \le r$, be the rank of the $j$-th signature gene.

**Definition.**

$$a = \max_{1 \le j \le s}\left( \frac{j}{s} - \frac{V(j)}{r} \right), \qquad b = \max_{1 \le j \le s}\left( \frac{V(j)}{r} - \frac{j - 1}{s} \right),$$

and the enrichment score is $\mathrm{ES} = a$ if $a > b$, and $\mathrm{ES} = -b$ otherwise. The definition uses every positive integer $s$, any $r\in\mathbb N$, and any list of $s$ natural-number ranks, including unsorted ranks. The fractions are real and $x/0=0$. The drug-profile setting above is the one used by Zhou et al. The choice $-b$ when $a=b$ is the convention in this definition; Zhou et al. and Sirota et al. specify only the two strict cases.

See [bounds for in-range ranks](bounds.md), [the value of $a$ for the top ranks](a-eq-of-top.md), and [the value of $b$ for the bottom ranks](b-eq-of-bottom.md). The interval bounds require $1\le V(j)\le r$ for every $j$, not that the ranks are sorted.

## Remarks

In the sorted drug-profile setting, $a$ and $b$ are the one-sided Kolmogorov–Smirnov distances between the empirical distribution of the signature ranks, scaled to $[0,1]$, and the uniform distribution: $a$ detects concentration near the top of the profile and $b$ near the bottom.

The source's claims beyond the statement above. In Zhou et al., the up- and down-regulated genes are scored separately. The combined score is $\mathrm{ES}_{\mathrm{up}}-\mathrm{ES}_{\mathrm{down}}$ when the signs differ and zero otherwise (Eq. (4)). The analysis assesses significance with random gene lists of matching sizes (Methods, "Gene set enrichment analysis", after Eq. (6)).

## Sources

- Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, *Network-based drug repurposing for novel coronavirus 2019-nCoV/SARS-CoV-2*, Cell Discov. 6 (2020), 14. <https://doi.org/10.1038/s41421-020-0153-3> (PMCID: PMC7073332). Methods, "Gene set enrichment analysis": Eqs. (5) and (6) and the rule after Eq. (6) for $a$, $b$ and ES; Eq. (4) for the combined score of the Remarks.
- M. Sirota et al., *Discovery and preclinical validation of drug indications using compendia of public gene expression data*, Sci. Transl. Med. 3 (2011), 96ra77, Methods, "Computational Pipeline" (after Lamb et al., Science 313 (2006)), <https://doi.org/10.1126/scitranslmed.3001318> (PMCID: PMC3502016).
