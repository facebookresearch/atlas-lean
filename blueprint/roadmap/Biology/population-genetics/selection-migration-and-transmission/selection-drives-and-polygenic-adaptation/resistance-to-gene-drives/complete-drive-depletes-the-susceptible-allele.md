# Complete drive depletes the susceptible allele

This page asks how one generation of transmission changes the frequency of the drive-susceptible allele when a gene drive distorts segregation completely in resistance-free heterozygotes and a complete, dominant resistance allele at an unlinked locus abolishes the distortion.

Take the two-locus drive/resistance model of [the transmission identities](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md). It has a drive locus with drive allele $A$ and drive-susceptible allele $a$, and a resistance locus with resistance allele $R$ and resistance-free allele $r$. A drive heterozygote $Aa$ with resistance genotype $G$ ($G = rr, Rr, RR$) transmits $A$ to a fraction $\tfrac12 + \delta_G$ of its gametes and $a$ to the remaining $\tfrac12 - \delta_G$ ($0 \le \delta_G \le \tfrac12$). All other genotypes segregate normally at the drive locus. The loci are unlinked ($c = \tfrac12$, where $c$ is the recombination rate between them). Distortion is complete in resistance-free heterozygotes ($\delta_{rr} = \tfrac12$), and resistance is complete and dominant ($\delta_{Rr} = \delta_{RR} = 0$). Let $p_a$ be the frequency of $a$ at the start of a generation, and let $p_a^*$ be its frequency among the gametes after transmission, before selection. Let $Z_{ij}$ be the frequency at the start of meiosis of diploids with $i$ copies of $A$ and $j$ copies of $R$. Let $H_{rr} = Z_{10}$ be the frequency of resistance-free drive heterozygotes ($Aa\,rr$).

**Lemma.** One generation of transmission gives $p_a^* = p_a - \frac{H_{rr}}{2}$.

## Proof sketch

With $\delta_{rr} = \tfrac12$, every gamete of an $Aa\,rr$ diploid carries $A$, so the $a$ allele loses $H_{rr}/2$. Every other genotype segregates normally at the drive locus.

## Depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Proof depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Sources

- R. Gomulkiewicz, M. L. Thies and J. J. Bull, "Evading resistance to gene drives", Genetics (2021), iyaa040, Equation (1), <https://doi.org/10.1093/genetics/iyaa040> (PMCID: PMC8045728).
