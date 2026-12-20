# Affected sib pairs at one susceptibility locus

At a single autosomal locus let the finite, nonempty allele set be $A$. Write $g=(u_0,u_1,v_0,v_1)$ for the two paternal and two maternal alleles, with the copies within each parent labeled in random order. Let $q$ be their joint law. Under random mating with [Hardy–Weinberg proportions](../../../population-genetics/hardy-weinberg-law/offspring-apply.md) and allele frequencies $p$, the four entries are independent with common law $p$.

Given $g$, take a [uniform](uniform-prior.md) [inheritance vector](inheritance-vector.md) $x=(s_1,t_1,s_2,t_2)\in\{0,1\}^4$. Child $j$ receives the ordered genotype $G_j(g,x)=(u_{s_j},v_{t_j})$. The number of copies shared identical by descent (IBD) in these transmissions is

$$
J(x)=\mathbf 1_{s_1=s_2}+\mathbf 1_{t_1=t_2}.
$$

It is the choice of parental copy that counts, not equality of allele values.

The penetrance $f:A\times A\to[0,1]$ gives the probability of disease for each ordered genotype. Given the parental alleles and transmissions, the two affection indicators are independent with probabilities $f(G_1(g,x))$ and $f(G_2(g,x))$. Let $B$ be the event that both children are affected. When $\Pr(B)>0$, the affected-pair sharing law is $z_i=\Pr(J=i\mid B)$ for $i=0,1,2$.

## Depends on

- [Inheritance vector](inheritance-vector.md)
- [Uniform prior](uniform-prior.md)
- [Hardy–Weinberg proportions](../../../population-genetics/hardy-weinberg-law/offspring-apply.md)

## Proof depends on

None.

## Sources

- N. Risch, [*Linkage strategies for genetically complex traits. I. Multilocus models*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1684987/), Am. J. Hum. Genet. 46 (1990), p. 223, single-locus model and (1).
- S. Dudoit and T. P. Speed, [*A score test for linkage using identity by descent data from sibships*](https://doi.org/10.1214/aos/1018031264), Ann. Statist. 27 (1999), §2, Figs. 1–2 and Table 1, pp. 945–949.
- S. Dudoit and T. P. Speed, [*Triangle constraints for sib-pair identity by descent probabilities under a general multilocus model for disease susceptibility*](https://statistics.berkeley.edu/sites/default/files/tech-reports/527.pdf#page=7), Berkeley Statistics Technical Report 527 (July 1998), §§1.2–1.3, 2–3.1 and 4, Tables 1–2, G1, G2 and (1), pp. 3–4, 7–10, 12–13. Locators refer to this open version of the [1999 chapter](https://doi.org/10.1007/978-1-4757-3103-3_10) (not read; unverified).
