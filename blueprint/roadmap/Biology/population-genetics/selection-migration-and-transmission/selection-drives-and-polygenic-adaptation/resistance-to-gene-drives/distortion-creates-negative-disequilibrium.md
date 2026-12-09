# Distortion creates negative disequilibrium

This page asks how one generation of transmission changes the linkage disequilibrium between a gene drive locus and an unlinked locus carrying a complete, dominant resistance allele, when the drive distorts segregation completely in resistance-free heterozygotes.

Take the two-locus drive/resistance model of [the transmission identities](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md). It has a drive locus with drive allele $A$ and drive-susceptible allele $a$, and a resistance locus with resistance allele $R$ and resistance-free allele $r$. A drive heterozygote $Aa$ with resistance genotype $G$ ($G = rr, Rr, RR$) transmits $A$ to a fraction $\tfrac12 + \delta_G$ of its gametes and $a$ to the remaining $\tfrac12 - \delta_G$ ($0 \le \delta_G \le \tfrac12$). All other genotypes segregate normally at the drive locus. The loci are unlinked ($c = \tfrac12$, where $c$ is the recombination rate between them). Distortion is complete in resistance-free heterozygotes ($\delta_{rr} = \tfrac12$), and resistance is complete and dominant ($\delta_{Rr} = \delta_{RR} = 0$). Assume random union of gametes.

Let $x_{ar}, x_{aR}, x_{Ar}, x_{AR}$ be the frequencies of the four haplotypes (gametes) at the start of a generation, and let $p_R = x_{aR} + x_{AR}$ be the frequency of $R$. Define $D = x_{ar}x_{AR} - x_{aR}x_{Ar}$, so $D < 0$ means that $a$ and $R$ occur together more often than at random. $D^*$ is the same quantity computed from the haplotype frequencies of the gametes after transmission, before selection. Let $Z_{ij}$ be the frequency at the start of meiosis of diploids with $i$ copies of $A$ and $j$ copies of $R$. Let $H_{rr} = Z_{10}$ be the frequency of resistance-free drive heterozygotes ($Aa\,rr$).

**Lemma.** One generation of transmission gives $D^* = \frac{D}{2} - \frac{p_R H_{rr}}{2}$. Free recombination halves $D$ every generation, while distortion creates negative disequilibrium through the term $-p_R H_{rr}/2$.

## Proof sketch

With $\delta_{rr} = \tfrac12$, every $Aa\,rr$ gamete carries $A$ and none carries $R$. The haplotype $aR$ therefore becomes relatively more common, which produces the term $-p_R H_{rr}/2$. The $D/2$ comes from free recombination.

## Depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Proof depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Sources

- R. Gomulkiewicz, M. L. Thies and J. J. Bull, "Evading resistance to gene drives", Genetics (2021), iyaa040, Equation (5), <https://doi.org/10.1093/genetics/iyaa040> (PMCID: PMC8045728).
