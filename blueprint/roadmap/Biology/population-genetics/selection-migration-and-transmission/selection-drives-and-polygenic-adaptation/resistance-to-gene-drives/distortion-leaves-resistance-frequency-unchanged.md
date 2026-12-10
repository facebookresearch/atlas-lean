# Distortion leaves resistance frequency unchanged

This page asks whether a gene drive's segregation distortion changes, during transmission, the frequency of a complete, dominant resistance allele that sits at an unlinked locus and abolishes the distortion.

Take the two-locus drive/resistance model of [the transmission identities](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md). It has a drive locus with drive allele $A$ and drive-susceptible allele $a$, and a resistance locus with resistance allele $R$ and resistance-free allele $r$. A drive heterozygote $Aa$ with resistance genotype $G$ ($G = rr, Rr, RR$) transmits $A$ to a fraction $\tfrac12 + \delta_G$ of its gametes and $a$ to the remaining $\tfrac12 - \delta_G$ ($0 \le \delta_G \le \tfrac12$). All other genotypes segregate normally at the drive locus. The loci are unlinked ($c = \tfrac12$, where $c$ is the recombination rate between them). Distortion is complete in resistance-free heterozygotes ($\delta_{rr} = \tfrac12$), and resistance is complete and dominant ($\delta_{Rr} = \delta_{RR} = 0$). Let $p_R$ be the frequency of $R$ at the start of a generation, and let $p_R^*$ be its frequency among the gametes after transmission, before selection.

**Lemma.** Distortion never changes the frequency of resistance directly: one generation of transmission gives $p_R^* = p_R$.

## Proof sketch

With $\delta_{Rr} = \delta_{RR} = 0$, every genotype that carries $R$ segregates normally, so $R$ reaches the gametes at its parental frequency. Distortion happens only in $Aa\,rr$ diploids, and none of their gametes carry $R$, so $p_R$ is untouched.

## Depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Proof depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Sources

- R. Gomulkiewicz, M. L. Thies and J. J. Bull, "Evading resistance to gene drives", Genetics (2021), iyaa040, Equation (3), section "Resistance has no advantage in the transmission stage", <https://doi.org/10.1093/genetics/iyaa040> (PMCID: PMC8045728).
