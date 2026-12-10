# Joint-cumulant reparametrization of haplotype frequencies

**Setting.** Consider $M$ biallelic loci with alleles coded $A_j\in\{0,1\}$, and a haplotype $h\in H=\{0,1\}^M$ drawn as $h\sim\mathrm{Mult}(1,\theta)$ with $\theta=(\theta_h)_{h\in H}$, $\theta_h\in(0,1)$, $\sum_h\theta_h=1$ ($2^M-1$ free parameters). As a law on the vector of haplotype-category counts, this one-trial multinomial law gives mass $\theta_h$ to the count vector of the single haplotype $h$.

**Joint cumulant.** For a set $A=\{A_1,\dots,A_M\}$ of random variables, let $\mathcal P_A$ be the set of partitions of $A$ into nonempty blocks. The joint cumulant is

$$\kappa(A)=\sum_{p\in\mathcal P_A}(-1)^{|p|-1}(|p|-1)!\prod_{b\in p}E\Bigl[\prod_{A_i\in b}A_i\Bigr].$$

For one variable it is the mean and for two it is the covariance.

**Lemma (reparametrization).** For a set $s$ of loci let $\eta_s=E\bigl[\prod_{j\in s}A_j\bigr]=\sum_{h\in H}\theta_h\prod_{j\in s}h_j$, so that $\eta_\emptyset=1$; it is also the mixed moment of the allele counts at the loci of $s$ under the one-trial multinomial law. For each nonempty $s$ put $\delta_s=\kappa(\{A_j:j\in s\})$. Then

$$\eta_s=\sum_{p\in\mathcal P_s}\prod_{b\in p}\delta_b\ \text{ for every set } s \text{ of loci},\qquad \theta_h=\sum_{t\subseteq Z(h)}(-1)^{|t|}\,\eta_{O(h)\cup t}\ \text{ for every } h\in H,$$

where $\mathcal P_s$ is the set of partitions of $s$ into nonempty blocks, $O(h)=\{j:h_j=1\}$ and $Z(h)=\{j:h_j=0\}$. Hence $\delta=(\delta_s)_{s\neq\emptyset}$ is a reparametrization of $\theta$.

First-order parameters are allele frequencies $\delta_j=E(A_j)=\eta_j$, second-order parameters are the usual pairwise LD coefficients

$$\delta_{jk}=\eta_{jk}-\delta_j\delta_k\qquad(j\neq k),$$

and for distinct loci $i,j,k$ the third-order LD parameter is

$$\delta_{ijk}=\eta_{ijk}-\delta_i\eta_{jk}-\delta_j\eta_{ik}-\delta_k\eta_{ij}+2\delta_i\delta_j\delta_k .$$

If $u$ and $v$ are nonempty disjoint sets of loci such that $(A_j)_{j\in u}$ and $(A_j)_{j\in v}$ are independent, then $\delta_{u\cup v}=0$. For every nonempty set $s$ of loci,

$$\delta_s=\eta_s-R_s,\qquad R_s=\sum_{p\in\mathcal P_s,\ |p|\ge2}\ \prod_{b\in p}\delta_b ,$$

and $R_s$ depends only on the $\delta_t$ with $t$ a nonempty proper subset of $s$.

## Remarks

The source's claims beyond the statement above.

- "Specifically, higher order parameters (corresponding to singletons, pairs, triples, etc.) only depend on lower order parameters and are independent of same or higher order parameters, given the lower order ones. This hierarchical structure enables us to construct direct optimization procedures avoiding the need for an EM algorithm." (Balliu et al. 2019, Section 2.3, "Parameter estimation")
- "The proposed method is applicable to phased and unphased data" (Section 1)

## Sources

- B. Balliu, J. J. Houwing-Duistermaat, S. Böhringer, "Powerful testing via hierarchical linkage disequilibrium in haplotype association studies", *Biometrical Journal* (2019), Lemma 1 and Equations (2)–(3) in "Reparametrization of the multinomial haplotype distribution", sections "Parameter estimation" and "Standardized LD parameters", <https://doi.org/10.1002/bimj.201800053>, PMCID PMC6637384.
- G. Peccati, M. S. Taqqu, "Moments, cumulants and diagram formulae for non-linear functionals of random measures", survey, arXiv:0811.1726v1 (2008), Section 3.1, property (iii), and Proposition 3.1, equations (3.4)–(3.5), <https://arxiv.org/abs/0811.1726v1>.
