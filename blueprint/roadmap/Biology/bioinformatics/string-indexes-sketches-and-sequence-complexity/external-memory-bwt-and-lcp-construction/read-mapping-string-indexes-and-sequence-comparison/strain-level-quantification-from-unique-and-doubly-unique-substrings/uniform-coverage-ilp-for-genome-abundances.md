# Uniform-coverage ILP for genome abundances

Reads come from a mixture of reference genomes, and the question is which genomes are present and in what abundances. This page defines the integer program that CAMMiQ uses for this question. It works from the read counts of each genome's indexed unique and doubly-unique substrings, under a model where coverage is uniform along each genome.

Let $S = \{s_1,\dots,s_m\}$ be reference genomes and $L$ the read length. The query is a set of $n$ reads of length $L$, and $|w|$ denotes the length of a string $w$. A substring of $s_i$ is *unique* if it occurs in no other genome and *doubly-unique* if it occurs in exactly one other genome $s_j$; a *shortest* one contains no proper substring with the same property. For each genome keep a set of $n_{u_i}$ shortest unique substrings $u_{i,l}$ ($1 \le l \le n_{u_i}$) and $n_{d_i}$ shortest doubly-unique substrings $d_{i,l}$ ($1 \le l \le n_{d_i}$). Each $d_{i,l}$ has a partner genome $j = j(i,l)$, which is the one other genome that contains it. The substrings that a read includes are *conflict-free* if at least one genome contains all of them. Let $c(\cdot)$ count the conflict-free reads of the query that contain each indexed substring. The variables $e(u_{i,l})$ and $e(d_{i,l})$ are the expected counts of these substrings. The constant $p_{\max}$ is a fixed upper bound on any abundance, and the sums over $i$ run over $1,\dots,m$.

**Definition.** With presence indicators $\delta_i \in \{0,1\}$, abundances $p_i \ge 0$ and an estimated per-base substitution error rate $\widehat{\mathrm{err}}$, the abundances solve
$$\min \sum_i \Bigl(\frac{1}{n_{u_i}}\sum_{l=1}^{n_{u_i}} |c(u_{i,l}) - e(u_{i,l})| + \frac{1}{n_{d_i}}\sum_{l=1}^{n_{d_i}} |c(d_{i,l}) - e(d_{i,l})|\Bigr)$$
subject to
$$e(u_{i,l}) = \frac{L - |u_{i,l}| + 1}{L}\, p_i\, (1-\widehat{\mathrm{err}})^{|u_{i,l}|}, \qquad e(d_{i,l}) = \frac{L - |d_{i,l}| + 1}{L}\,(p_i + p_j)\,(1-\widehat{\mathrm{err}})^{|d_{i,l}|},$$
$p_i \le \delta_i p_{\max}$, $\delta_i = 0$ for genomes whose unique and doubly-unique counts both fall below a noise threshold, a lower bound on $p_i$ for $\delta_i = 1$ tied to the observed coverage of its indexed substrings, and the read budget $\sum_i |s_i|\, p_i \le nL$. The absolute values are linearized by auxiliary variables $\gamma \ge \pm(c - e)$, giving a mixed integer linear program.

The expected counts encode the assumption that coverage is uniform along each genome: a substring of length $\ell \le L$ lies inside $L - \ell + 1$ of the $L$ read placements covering a position, and is error free with probability $(1-\widehat{\mathrm{err}})^{\ell}$ under independent substitutions.

## Depends on

None.

## Proof depends on

None.

## Expansion

A read from genome $s_i$ contains a fixed length-$\ell$ substring of $s_i$ when its start lies in a window of $L-\ell+1$ positions, which gives the coverage factor. Doubly-unique substrings let a genome without any unique substrings be detected, because its share of a shared substring's coverage must make the coverage of both partner genomes uniform at the same time.

## Sources

- K. Zhu, A. A. Schäffer, W. Robinson, J. Xu, E. Ruppin, A. F. Ergun, Y. Ye and S. C. Sahinalp, "Strain level microbial detection and quantification with applications to single cell metagenomics", Nature Communications 13 (2022), 6430, <https://doi.org/10.1038/s41467-022-33869-7>, PMCID PMC9616933. Methods, query processing stage 2 (constraints (1)–(6) and the linearization of the absolute values).
