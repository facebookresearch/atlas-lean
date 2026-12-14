# iSAFE score aggregated over windows

Let $R$ be the binary matrix of $n$ sampled haplotypes at the sites of a region, $W$ a set of windows (sets of sites) and $S_1$ a set of sites. For a site $e$ and a window $w$, let $\Psi_{e,w} = \max\{\mathrm{SAFE}_w(e), 0\}$, where $\mathrm{SAFE}_w(e)$ is the [SAFE score](safe-score-from-haplotype-allele-frequency-scores.md) of $e$ in the haplotypes restricted to the sites of $w \cup \{e\}$ (site $e$ inserted into window $w$), read as $0$ when there is none. Define the window weights and the **iSAFE score**

$$\alpha(w) = \frac{\sum_{e' \in S_1} \Psi_{e',w}}{\sum_{w' \in W} \sum_{e' \in S_1} \Psi_{e',w'}}, \qquad \mathrm{iSAFE}(e) = \sum_{w \in W} \Psi_{e,w}\, \alpha(w),$$

with $0/0$ read as $0$, for every site $e$ of the region, including those outside $S_1$.

## Sources

- A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, "Identifying the favored mutation in a positive selective sweep", *Nature Methods* 15 (2018), Online Methods Eqs. (4)–(5), where $W$ is a set of windows of 300 SNPs overlapping by half covering a large region and $S_1$ the set of the top-scoring mutation of each window (section "iSAFE: integrated Selection of Allele Favored by Evolution"), <https://doi.org/10.1038/nmeth.4606> (PMC6231406). The definition for general $W$ and $S_1$ is introduced here.
