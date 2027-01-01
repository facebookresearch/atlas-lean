# Genotype likelihood of biallelic sequencing reads

Fix a biallelic site and one sample of ploidy $m \ge 1$. Its genotype $g \in \{0, 1, \dots, m\}$ is the number of reference alleles among its $m$ chromosome copies. Suppose $k$ reads cover the site, the reads with index $j < l$ ($l \in \mathbb{N}$, with no separate $l \le k$ restriction needed: all $k$ reads are reference when $l \ge k$) equal the reference allele and the remaining $k - l$ equal the alternative allele, and let $\epsilon_j \in [0, 1]$ be the error probability of the $j$-th base. Assume that the reads are drawn independently, each from one of the $m$ copies uniformly at random, that the $j$-th base is erroneous with probability $\epsilon_j$ independently of the copy it was drawn from, that an erroneous base shows the other allele, and that errors on different reads are independent. Then the likelihood of the read data $d$ given $g$ is

$$\mathcal{L}(g) = \Pr\{d \mid g\} = \frac{1}{m^k} \prod_{j=1}^{l} \bigl[(m - g)\,\epsilon_j + g\,(1 - \epsilon_j)\bigr] \prod_{j=l+1}^{k} \bigl[(m - g)(1 - \epsilon_j) + g\,\epsilon_j\bigr].$$

For different samples the likelihoods are assumed independent, so the likelihood of all data is the product over samples.

## Sources

- H. Li, *A statistical framework for SNP calling, mutation discovery, association mapping and population genetical parameter estimation from sequencing data*, Bioinformatics 27 (2011), 2987–2993. <https://doi.org/10.1093/bioinformatics/btr509> (PMCID: PMC3198575) Section 2.2, Equation (2); independence assumptions in Section 2.1.
