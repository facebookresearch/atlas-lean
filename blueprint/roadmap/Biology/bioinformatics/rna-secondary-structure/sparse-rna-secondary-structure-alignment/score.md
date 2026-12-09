# Alignment score

Given base-pair substitution scores $S_{str}$ and sequence similarity
scores $S_{seq}$, the score of an alignment $\mathcal A$ of the regions $[s, t)$ of $a$ and
$[s', t')$ of $b$ is the sum of $S_{str}(p, p')$ over its matched pairs plus the loop score of
its sorted cut points. This is Equation (1) of the source with the weights $w_1$ and $w_2$
absorbed into $S_{str}$ and $S_{seq}$; unmatched base pairs are not penalized.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Preliminaries and definitions": Equation (1).
