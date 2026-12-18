# Hardy–Weinberg genotype prior

At a site with two alleles, fix one as the counted allele. Let $m\ge 1$ be the integer number of chromosome copies at the site and let $p\in[0,1]$ be the probability that a copy carries the counted allele. In the Hardy–Weinberg model the copies are sampled independently with this common probability. For each $g\in\{0,\ldots,m\}$, the prior mass of a genotype with exactly $g$ counted copies is

$$q_g(p)=\binom{m}{g}p^g(1-p)^{m-g}.$$

Here $\binom{m}{g}$ counts the $g$-element subsets of the $m$ copy positions, and a factor with exponent zero is $1$, including at $p=0$ and $p=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Li, "A statistical framework for SNP calling, mutation discovery, association mapping and population genetical parameter estimation from sequencing data", Bioinformatics 27 (2011), 2987–2993, doi:10.1093/bioinformatics/btr509; arXiv:1203.6372v3, Section 2.3.1, equation (4).
