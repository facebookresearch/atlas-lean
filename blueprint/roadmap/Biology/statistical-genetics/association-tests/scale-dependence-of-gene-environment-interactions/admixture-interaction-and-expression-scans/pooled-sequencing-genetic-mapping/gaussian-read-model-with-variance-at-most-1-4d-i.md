# Gaussian read model with variance at most 1/(4d_i)

This page models the sequencing reads from one chromosome block of a pooled sample. It describes how the fraction of informative reads that show the first parent's allele depends on the pool's allele fraction in that block, and how a normal law approximates this read sampling.

A pool of $N$ haploid segregants from a cross between two parental strains is sequenced. Divide a chromosome into blocks $i = 1, \dots, L$ and let $x_i$ be the fraction of the pool carrying the first parent's allele in block $i$. $d_i$ is the number of informative reads in block $i$, that is, mapped reads that cover a polymorphism telling the two parental alleles apart, and $y_i$ is the fraction of these reads that show the first parent's allele. $\mathrm{Bin}(n, q)$ is the binomial law of the number of successes in $n$ independent trials with success probability $q$, $\mathcal N(m, s^2)$ is the normal law with mean $m$ and variance $s^2$, and $v_i$ is the observation noise in block $i$.

**Lemma.** With $d_i$ informative reads in block $i$ and observed allele fraction $y_i$, $d_i y_i \sim \mathrm{Bin}(d_i, x_i)$, approximated by $y_i = x_i + v_i$, $v_i \sim \mathcal N(0, x_i(1-x_i)/d_i)$ with variance at most $1/(4 d_i)$.

## Depends on

- [Binomial probability mass function](../../../../../cancer-genomics/detection-power-for-somatic-mutations/binom-pmf.md): the read counts

## Proof depends on

None.

## Sources

- M. D. Edwards, D. K. Gifford, "High-resolution genetic mapping with pooled sequencing", BMC Bioinformatics 13 (Suppl. 6) (2012), S8, <https://doi.org/10.1186/1471-2105-13-s6-s8> (PMC3358661), Methods, "Emission probabilities" and "Inference: continuous approximation".
