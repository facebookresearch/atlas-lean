# SINGER re-scaling window mutation count

**Definition (Deng, Nielsen and Song, preprint, §4.3, p. 10).** Let $W\subseteq[0,\infty)$ be a time interval and let $\mathcal{M}$ be a finite set of mutations mapped to branches in an inferred ancestral recombination graph. For each $m\in\mathcal{M}$, let $I_m\subseteq[0,\infty)$ be the time interval of the branch carrying $m$ at its locus. Write $|J|$ for the duration of an interval $J$, with $|\emptyset|=0$, and assume $0<|I_m|<\infty$ for every $m\in\mathcal{M}$. The fractional mutation count assigned to $W$ is

$$
M(W)=\sum_{m\in\mathcal{M}}\frac{|I_m\cap W|}{|I_m|}.
$$

For re-scaling, SINGER chooses windows with equal total branch length across marginal trees, weighting each tree's contribution by its genomic span. The count for a single window does not require this partition to be specified.

## Sources

- Y. Deng, R. Nielsen and Y. S. Song, *Robust and accurate Bayesian inference of genome-wide genealogies for hundreds of genomes*, Nat. Genet. 57 (2025), 2124–2135. <https://doi.org/10.1038/s41588-025-02317-9>. Locator: March 16, 2024 preprint, §4.3, p. 10, first paragraph. <https://doi.org/10.1101/2024.03.16.585351>
