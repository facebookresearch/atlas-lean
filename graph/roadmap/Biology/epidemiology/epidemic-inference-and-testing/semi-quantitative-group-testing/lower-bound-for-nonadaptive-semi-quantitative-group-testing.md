# Lower bound for nonadaptive semi-quantitative group testing

**Setting.** A population of $n$ individuals is screened by pooled qPCR tests. Each individual is infected independently with a constant probability $p\in(0,1)$. In **semi-quantitative group testing** (SQGT) with saturation level $m\ge1$, a test applied to a pool returns $i$ if the pool contains exactly $i$ infected individuals for $i<m$, and returns "$\ge m$" otherwise; $m=1$ is classical binary group testing, and larger $m$ models the extra information in qPCR amplification curves (cycle-threshold values) up to their saturation limit. A *nonadaptive* scheme fixes all pools in advance, and it must recover every infection status with error probability at most $\varepsilon$.

**Theorem 1.** For every $m\ge1$ and every constant $p\in(0,1)$ there is a constant $\varepsilon(m,p)>0$ such that every nonadaptive SQGT scheme with error probability below $\varepsilon(m,p)$ uses at least $n/m$ tests.

## Sources

- A. Nambiar, C. Pan, V. Rana, M. Cheraghchi, "Semi-quantitative group testing for efficient and accurate qPCR screening of pathogens with a wide range of loads", *BMC Bioinformatics* 25(1) (2024), 195, Theorem 1 (Supplementary Information, lower bounds for nonadaptive probabilistic SQGT), <https://doi.org/10.1186/s12859-024-05798-3> (preprint arXiv:2307.16352).
