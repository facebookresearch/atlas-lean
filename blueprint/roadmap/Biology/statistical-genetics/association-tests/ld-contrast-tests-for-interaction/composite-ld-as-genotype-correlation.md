# Composite LD as genotype correlation

This page concerns two biallelic loci whose linkage phase is unknown, so that only genotypes are observed. It asks how the composite linkage disequilibrium, a phase-free analogue of gametic linkage disequilibrium, relates to the sample correlation of additive genotype codes at the two loci.

**Setting.** For biallelic loci $A,B$ with allele frequencies $p=p(A)$, $q=p(B)$, gametic LD is $D=p(AB)-p(A)p(B)$, where $p(AB)$ is the frequency of gametes that carry both $A$ and $B$. When phase is unknown, the composite LD

$$\mathrm{CLD}=p_{AB}+p_{A/B}-2p(A)p(B)$$

sums the frequency of $A$ and $B$ on the same gamete ($p_{AB}$) and on the two different gametes of an individual ($p_{A/B}$). Here $p_{AA}$ and $p_{BB}$ are the frequencies of the homozygous genotypes $AA$ and $BB$, and $\hat r_{\text{allele}}$ is the sample correlation of the $0/1$ allele values of the two loci on haplotypes.

**Theorem.** With additive $0/1/2$ genotype codes, the sample correlation of genotypes satisfies
$$\hat r_{\text{genotype}}=\frac{\mathrm{CLD}}{\sqrt{(p(1-p)+D_A)(q(1-q)+D_B)}}\approx\frac{\mathrm{CLD}}{\sqrt{p(1-p)q(1-q)}},$$
where $D_A=p_{AA}-p^2$ and $D_B=p_{BB}-q^2$ are Hardy–Weinberg disequilibria (near $0$ after quality control). In particular, $\mathrm{CLD}$ is (up to scaling) the sample covariance of the two genotype codes, the analogue of $\hat r_{\text{allele}}=D/\sqrt{p(1-p)q(1-q)}$ for haplotypes.

## Depends on

- [Gametic linkage disequilibrium](../../../quantitative-genetics/dominance-linkage-disequilibrium/ld-d.md)
- [Deviation from Hardy–Weinberg proportions](../../../population-genetics/hardy-weinberg-law/hw-deviation.md)

## Proof depends on

- [Gametic linkage disequilibrium](../../../quantitative-genetics/dominance-linkage-disequilibrium/ld-d.md)
- [Deviation from Hardy–Weinberg proportions](../../../population-genetics/hardy-weinberg-law/hw-deviation.md)

## Expansion

Using genotypes instead of phased haplotypes amounts to splitting double heterozygotes equally between the two phases, which is why CLD is a genotype covariance.

## Sources

- Zhang S, Jiang W, Ma RC, Yu W, "Region-based interaction detection in genome-wide case-control studies" (2019), equations (2)-(4), section "LD contrast test for SNP interaction detection", <https://doi.org/10.1186/s12920-019-0583-7>, PMCID PMC6936067.
