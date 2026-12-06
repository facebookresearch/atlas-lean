# Dirichlet-marginal dependence ratio of alignment columns

For a pair of columns $i, j$ of a multiple alignment of protein sequences, let $n$ be the number of sequences with a residue, not a gap, in both columns. Over these $n$ sequences let $n^{ij}_{\alpha\beta}$ count the residue pairs $(\alpha, \beta)$ ($\alpha$, $\beta$ over the 20 amino acids), and let $n^i_\alpha = \sum_\beta n^{ij}_{\alpha\beta}$ and $n^j_\beta = \sum_\alpha n^{ij}_{\alpha\beta}$ count the residues of each column; $D_i$, $D_j$ and $D_{ij}$ are the corresponding column and pair data. With a symmetric Dirichlet prior of parameter $\lambda$ on the letter distribution of a column and $\lambda'$ on the joint distribution of a pair, integrating out the unknown distributions gives

$$P(D_i) = \frac{\Gamma(20\lambda)}{\Gamma(n + 20\lambda)} \prod_{\alpha} \frac{\Gamma(n^i_\alpha + \lambda)}{\Gamma(\lambda)}, \qquad P(D_{ij}) = \frac{\Gamma(20^2 \lambda')}{\Gamma(n + 20^2 \lambda')} \prod_{\alpha\beta} \frac{\Gamma(n^{ij}_{\alpha\beta} + \lambda')}{\Gamma(\lambda')},$$

and the statistical dependence of columns $i$ and $j$ is the ratio

$$R_{ij} = \frac{P(D_{ij})}{P(D_i) P(D_j)},$$

and $R_{ij} \approx e^{n I_{ij}}$ for large $n$, where $I_{ij}$ is the mutual information between columns $i$ and $j$, that of the empirical joint distribution of their residue pairs. Consistency of the single-column and pair priors in a dependence-tree model requires $\lambda = 20 \lambda'$. Pairs in which either residue is a gap are thus excluded from the counts.

## Remarks

**The source's version.** Burger and van Nimwegen write the single-column marginal as

$$P(D_i) = \frac{\Gamma(20\lambda)}{\Gamma(n + 20\lambda)} \prod_{a} \frac{\Gamma(n^i_a + \lambda)}{\Gamma(\lambda)} \qquad (2)$$

"where $n$ is the number of sequences in the alignment", and add: "Importantly, when determining the counts $n^{ij}_{ab}$ and $n^i_a$ in order to determine $R_{ij}$, we discard all pairs of residues within a given sequence where either $a$ or $b$ is a gap." (Materials and Methods, "Probabilistic model"). With $n$ the number of sequences, equation (2) fails on an alignment with a gap, see the Expansion; the statement takes $n$ to be the number of gap-free pairs. On the priors they write: "Here, we set the parameter $\lambda'$ of the Dirichlet prior for the joint probability distribution to $0.5$. As shown in [28], in the context of a dependence tree model, consistency requires that $\lambda$ equals $20\lambda'$." (after equation (3)).

## Expansion

Each $P$ is a Dirichlet–multinomial marginal likelihood: the probability of the observed column under a letter distribution drawn from the prior. As the source notes, "Treating gaps as a 21st amino acid causes strong spurious correlations between residues that are close in primary sequence since gaps usually come in blocks (data not shown)."

Derived here, not stated in the source: Stirling's formula turns $\log \Gamma(n p + \lambda)$ into $np \log(np) - np + O(\log n)$, and the leading terms of $\log P(D_{ij}) - \log P(D_i) - \log P(D_j)$ combine into $n \sum_{\alpha\beta} \hat p_{\alpha\beta} \log \bigl(\hat p_{\alpha\beta}/(\hat p_\alpha \hat p_\beta)\bigr) = n I_{ij}$; so $\log R_{ij} = n I_{ij} + O(\log n)$ as $n \to \infty$, which sharpens the source's $R_{ij} \approx e^{n I_{ij}}$, and $R_{ij}$ is a Bayesian, finite-sample version of $e^{n I_{ij}}$ that automatically penalizes the $20^2 - 1$ free parameters of a joint distribution. The constraint $\lambda = 20\lambda'$ makes the marginal of the pair prior on one column equal to the single-column prior. With $n$ the number of sequences, as the source defines it, equation (2) fails as soon as a column has a gap. For $N = 2$ sequences with columns $x = (a, \text{gap})$ and $y = (b, b')$, the gap pair is discarded, so $n^i_a = 1$ and every other count of column $i$ is $0$; with $n = 2$, equation (2) gives

$$\frac{\Gamma(20\lambda)}{\Gamma(2 + 20\lambda)} \cdot \frac{\Gamma(1 + \lambda)}{\Gamma(\lambda)} = \frac{1}{20(20\lambda + 1)},$$

while the Dirichlet integral, the prior mean $\lambda/(20\lambda)$ of the probability of $a$, is $1/20$, which the formula gives with $n = 1$, the number of gap-free pairs.

## Sources

- Burger L, van Nimwegen E. Disentangling direct from indirect co-evolution of residues in protein alignments. *PLoS Computational Biology* (2010), Materials and Methods, "Probabilistic model", "Calculating posteriors" and "Phylogenetic correction", equations (2)–(15) and (27). DOI <https://doi.org/10.1371/journal.pcbi.1000633>. PMCID PMC2793430.
