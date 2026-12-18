# Poisson-binomial test for frequently mutated regulatory elements

Let a cohort of $S$ tumour samples have $n_k$ noncoding single-nucleotide variants called in sample $k$, over regions of interest covering $n_{\mathrm{cov}}$ base pairs, and let $E$ regulatory elements be tested, element $i$ having length $n_i$ base pairs and $s_i$ samples carrying at least one mutation in it. Write $p_k = n_k / n_{\mathrm{cov}}$, with $p_k = 0$ when $n_{\mathrm{cov}} = 0$, and $\pi_{i,k} = 1 - (1 - p_k)^{n_i}$, and let

$$P_i = \sum_{j = s_i}^{S} \;\sum_{\substack{A \subseteq \{1, \dots, S\} \\ |A| = j}} \;\prod_{k \in A} \pi_{i,k} \prod_{k \notin A} \bigl(1 - \pi_{i,k}\bigr)$$

be the upper tail at $s_i$ of the Poisson-binomial mass function of the vector $\bigl[\pi_{i,k}\bigr]_{k=1,\dots,S}$. The elements called **frequently mutated** at false discovery rate level $q$ are those that the Benjamini–Hochberg step-up procedure at level $q$ rejects: with $k^*$ the largest $k \in \{0, \dots, E\}$ such that at least $k$ of the $P_i$ are at most $q k / E$, the elements $i$ with $P_i \le q k^* / E$.

## Remarks

**The source's claims beyond the statement above.**

Methods, "Identifying FMREs": FMREs are found with a Poisson binomial distribution (PBD) whose probability vector has each sample's background mutation rate as an entry. With $X_i$($X_i \in [0,232]$) the random count of samples mutated at least once in the $i$th RE, $X_i$ is PBD-distributed with probability vector $p = \left[ 1 - \left( 1 - p_k \right)^{n_i} \right]_k$, $n_i$ being the length in base pairs of the $i$th RE and $p_k$ sample $k$'s global background rate ($k \in [1,232]$), estimated empirically as sample $k$'s total count of non-coding SNVs ($n_k$) divided by the total coverage in base pairs ($n_{\mathrm{cov}}$) of the regions studied, the H3K27ac-positive ones:

$$p_k = \frac{n_k}{n_{\mathrm{cov}}}$$

To test whether $s_i$, the observed count of samples mutated in the $i$th RE, is unexpectedly large, the source computes the probability that at least $s_i$ samples are mutated, *P*-value$_i$ = $P(X_i \ge s_i)$, and adjusts the *P*-values by the Benjamini–Hochberg method.

Results: with the false discovery rate (FDR) set to 0.25, 25 FMREs are found over all histotypes (Fig. 3a–c).

## Sources

- R. I. Corona et al., "Non-coding somatic mutations converge on the PAX8 pathway in ovarian cancer", Nature Communications 11 (2020) 2020, Methods, "Identifying FMREs", and Results (the false discovery rate), <https://doi.org/10.1038/s41467-020-15951-0> (PMC7181647).
