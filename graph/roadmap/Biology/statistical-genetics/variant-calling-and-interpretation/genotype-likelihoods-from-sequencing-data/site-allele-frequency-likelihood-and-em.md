# Site allele frequency likelihood and its EM iteration

Let $n$ samples have ploidies $m_1, \dots, m_n$, total $M = \sum_i m_i$, and [genotype likelihoods](genotype-likelihood-of-biallelic-reads.md) $\mathcal{L}_i(g)$, $0 \le g \le m_i$. Each ploidy is positive. Sample $i$ has $k_i$ ordered biallelic reads, the first $l_i\le k_i$ reporting reference, with error probabilities in $[0,1]$. Assume Hardy–Weinberg equilibrium with reference allele frequency $\psi \in [0, 1]$, so that $g_i \sim \mathrm{Binom}(m_i, \psi)$ with mass function $f_{m}(g; \psi) = \binom{m}{g} \psi^g (1 - \psi)^{m-g}$, independently across samples. The likelihood at $\psi$ is the probability of observing those read vectors:

$$\mathcal{L}(\psi) = \prod_{i=1}^{n} \sum_{g=0}^{m_i} \mathcal{L}_i(g)\, f_{m_i}(g; \psi).$$

Treating the genotypes as missing data, suppose $M>0$ and every sample's likelihood sum at $\psi^{(t)}$ is positive. The next frequency is the conditional expected total reference dosage divided by $M$:

$$\psi^{(t+1)} = \frac{1}{M} \sum_{i=1}^{n} \frac{\sum_{g=0}^{m_i} g\, \mathcal{L}_i(g)\, f_{m_i}(g; \psi^{(t)})}{\sum_{g=0}^{m_i} \mathcal{L}_i(g)\, f_{m_i}(g; \psi^{(t)})}.$$

Outside these conditions no EM update is specified.

## Remarks

The source's claims beyond the statement above. Li (2011), §2.3.1: when the estimate has not converged within 10 rounds, the method falls back on Brent's method.

## Sources

- H. Li, *A statistical framework for SNP calling, mutation discovery, association mapping and population genetical parameter estimation from sequencing data*, Bioinformatics 27 (2011), 2987–2993. <https://doi.org/10.1093/bioinformatics/btr509> (PMCID: PMC3198575) Section 2.3.1, Equations (3)–(5).
