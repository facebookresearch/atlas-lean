# General closed form of the expected cross value

This page concerns the expected cross value (ECV) of a pair of parents. The ECV is the expected number of desirable alleles in a gamete produced by a child of the two parents. The page gives the ECV for a general first-locus probability $\alpha_0$, without assuming unbiased segregation.

**Genotype matrix.** For an individual $k$ and $N$ biallelic loci, $L^k\in\{0,1\}^{N\times2}$ has $L^k_{i,j}=1$ iff the allele at locus $i$ on the haplotype received from parent $j$ is desirable.

**Inheritance distribution.** A random vector $J\in\{0,1\}^N$ follows $\mathcal I(r,\alpha_0)$, with recombination frequencies $r\in[0,0.5]^{N-1}$ between consecutive loci, if $\Pr(J_1=0)=\alpha_0$ and, for $i\ge2$, conditionally on the earlier loci,

$$\Pr(J_i=J_{i-1}\mid J_1,\dots,J_{i-1})=1-r_{i-1},\qquad \Pr(J_i=1-J_{i-1}\mid J_1,\dots,J_{i-1})=r_{i-1}.$$

So the probability of a switch between loci $i-1$ and $i$ is $r_{i-1}$, whatever the states of the earlier loci. Here $J_i=0$ means locus $i$ of the gamete is copied from the first haplotype (column) and $J_i=1$ from the second. The gamete of an individual with genotype matrix $L$ is $g=\mathrm{gam}(L,J)$ with $g_i=L_{i,1}(1-J_i)+L_{i,2}J_i$.

**Recursion.** Define $\phi_1(r)=0$, $\phi_2(r)=r_1$ and $\phi_i(r)=r_{i-1}+(1-2r_{i-1})\phi_{i-1}(r)$ for $i\ge3$.

**Expected cross value.** Cross parents $L^1,L^2$ with independent $J^1,J^2,J^3\sim\mathcal I(r,\alpha_0)$. The child is $[g^1,g^2]$ with $g^k=\mathrm{gam}(L^k,J^k)$, and its gamete is $g^3=\mathrm{gam}([g^1,g^2],J^3)$. The ECV is $\mathrm{ECV}(L^1,L^2,r,\alpha_0)=\mathbb E\sum_ig^3_i$, the expected number of desirable alleles in $g^3$, where $\mathbb E$ denotes expectation.

**Theorem.** Writing $q_i=1-\alpha_0+(2\alpha_0-1)\phi_i(r)$, the expected cross value $\mathrm{ECV}=\mathrm{ECV}(L^1,L^2,r,\alpha_0)$ satisfies

$$\mathrm{ECV}=\sum_{i=1}^N\Big[L^1_{i,1}+q_i\big(L^1_{i,2}-2L^1_{i,1}+L^2_{i,1}\big)+q_i^2\big(L^2_{i,2}+L^1_{i,1}-L^1_{i,2}-L^2_{i,1}\big)\Big].$$

## Expansion

$g^3_i$ is linear in $J^3_i$ and in the entries of $g^1,g^2$, and the $J^k$ are independent. So $\mathbb Eg^3_i=(1-q_i)^2L^1_{i,1}+q_i(1-q_i)(L^1_{i,2}+L^2_{i,1})+q_i^2L^2_{i,2}$, which expands to the formula above. Linearity of the ECV in the binary genotype entries is what makes parental selection, including multi-trait versions with one genotype matrix per trait, an integer linear program.

## Sources

- Ahadi P, Balasundaram B, Borrero JS, Chen C, "Development and optimization of expected cross value for mate selection problems" (2024), Remark 1, <https://doi.org/10.1038/s41437-024-00697-y>, PMCID PMC11286873.
