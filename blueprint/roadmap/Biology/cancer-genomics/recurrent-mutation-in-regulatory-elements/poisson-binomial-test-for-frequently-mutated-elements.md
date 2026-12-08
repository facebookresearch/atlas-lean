# Poisson-binomial test for frequently mutated regulatory elements

Let a cohort of $S$ tumour samples have $n_k$ noncoding single-nucleotide variants called in sample $k$, over regions of interest covering $n_{\mathrm{cov}}$ base pairs, and let $E$ regulatory elements be tested, element $i$ having length $n_i$ base pairs and $s_i$ samples carrying at least one mutation in it. Write $p_k = n_k / n_{\mathrm{cov}}$, with $p_k = 0$ when $n_{\mathrm{cov}} = 0$, and $\pi_{i,k} = 1 - (1 - p_k)^{n_i}$, and let

$$P_i = \sum_{j = s_i}^{S} \;\sum_{\substack{A \subseteq \{1, \dots, S\} \\ |A| = j}} \;\prod_{k \in A} \pi_{i,k} \prod_{k \notin A} \bigl(1 - \pi_{i,k}\bigr)$$

be the upper tail at $s_i$ of the Poisson-binomial mass function of the vector $\bigl[\pi_{i,k}\bigr]_{k=1,\dots,S}$. The elements called **frequently mutated** at false discovery rate level $q$ are those that the Benjamini–Hochberg step-up procedure at level $q$ rejects: with $k^*$ the largest $k \in \{0, \dots, E\}$ such that at least $k$ of the $P_i$ are at most $q k / E$, the elements $i$ with $P_i \le q k^* / E$.

## Remarks

**The source's claims beyond the statement above.**

> To identify FMREs we used a Poisson binomial distribution (PBD) with a vector of probabilities, i.e., one background mutation rate for each sample. Let $X_i$($X_i \in [0,232]$) be a random variable that represents the number of samples with at least one mutation in the $i$th RE, then $X_i$ follows a PBD with a vector of probabilities $p = \left[ 1 - \left( 1 - p_k \right)^{n_i} \right]_k$, where $n_i$ is the size of the $i$th RE in base pairs, and $p_k$ is the global background rate of sample $k$ ($k \in [1,232]$) empirically estimated by the ratio of the total number of non-coding SNVs in sample $k$ ($n_k$) over the total coverage of the regions of interest in base pairs, (the H3K27ac-positive regions) ($n_{\mathrm{cov}}$):
>
> $$p_k = \frac{n_k}{n_{\mathrm{cov}}}$$
>
> To determine whether the observed number of mutated samples in the $i$th RE ($s_i$), we calculate the probability of having at least $s_i$ samples mutated, i.e., *P*-value$_i$ = $P(X_i \ge s_i)$. *P*-values were adjusted used the Benjamini–Hochberg method.

— Methods, "Identifying FMREs".

> We identified 25 FMREs across all histotypes at a false discovery rate (FDR) of 0.25 (Fig. 3a–c).

— Results.

## Sources

- R. I. Corona et al., "Non-coding somatic mutations converge on the PAX8 pathway in ovarian cancer", Nature Communications 11 (2020) 2020, Methods, "Identifying FMREs", and Results (the false discovery rate), <https://doi.org/10.1038/s41467-020-15951-0> (PMC7181647).
