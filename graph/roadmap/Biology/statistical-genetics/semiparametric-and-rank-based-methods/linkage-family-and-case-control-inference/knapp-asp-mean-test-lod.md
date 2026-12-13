# Equivalence of the affected-sib-pair mean test and the LOD score under a recessive model

For affected sib pairs typed at a fully informative marker, the LOD score under a fully penetrant recessive model with a rare disease allele, maximized over the recombination fraction, is a nondecreasing function of total IBD sharing, so the test is the one-sided mean test.

Let $n\ge1$ independent nuclear families each contribute one affected sib pair, typed at a fully informative marker linked to the disease locus with unknown recombination fraction $\theta\in[0,\tfrac12]$; assume the disease is fully penetrant recessive, both parents in every family are heterozygous carriers, each affected sib therefore carries both parental disease alleles, and meioses are independent; let $N_i\in\{0,1,2\}$ be the number of marker alleles shared IBD by pair $i$ and $T=\sum_iN_i$.

**Theorem (Knapp, Seuchter and Baur, 1994).** Under the hypotheses above each parent transmits an IBD marker allele to both sibs independently with probability $\psi=\theta^2+(1-\theta)^2\in[\tfrac12,1]$, so $T\sim\mathrm{Bin}(2n,\psi)$, and

$$
\max_{0\le\theta\le1/2}\mathrm{LOD}(\theta)=T\log_{10}(2\hat\psi)+(2n-T)\log_{10}\bigl(2(1-\hat\psi)\bigr),\qquad \hat\psi=\max\Bigl(\tfrac12,\tfrac{T}{2n}\Bigr),
$$

with $0\log0=0$; this is zero for $T\le n$ and strictly increasing in $T$ for $T\ge n$. Hence the likelihood ratio test of $\theta=\tfrac12$ rejects exactly for large $T$, the one-sided affected-sib-pair mean test.

## Depends on

None.

## Proof depends on

- [Holmans' possible triangle for affected sib pairs](../../family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/holmans-possible-triangle-for-affected-sib-pair-ibd-sharing.md)
- [Genotype law of two relatives sharing alleles identical by descent](../../family-based-and-pedigree-methods/risch-recurrence-risk-ratios-for-multilocus-trai/ibd-pair-law.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. ASP likelihood under recessive inheritance.
2. Monotonicity in total IBD sharing.
3. Equivalence and local optimality of the mean test.

## Sources

- [M. Knapp, S. A. Seuchter and M. P. Baur, *Linkage analysis in nuclear families. 2: Relationship between affected sib-pair tests and lod score analysis*, Human Heredity 44 (1994), 44-51](https://doi.org/10.1159/000154188)
