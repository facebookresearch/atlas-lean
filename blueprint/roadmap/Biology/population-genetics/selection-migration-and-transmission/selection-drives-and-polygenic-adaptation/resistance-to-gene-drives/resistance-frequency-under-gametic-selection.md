# Resistance frequency under gametic selection

This page asks how selection on gametes changes the frequency of a possibly costly resistance allele after a gene drive has acted during transmission. The setting is a two-locus model with multiplicative gametic fitnesses at the drive and resistance loci.

Take the two-locus drive/resistance model of [the transmission identities](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md). It has a drive locus with drive allele $A$ and drive-susceptible allele $a$, and a resistance locus with resistance allele $R$ and resistance-free allele $r$. A drive heterozygote $Aa$ with resistance genotype $G$ ($G = rr, Rr, RR$) transmits $A$ to a fraction $\tfrac12 + \delta_G$ of its gametes and $a$ to the remaining $\tfrac12 - \delta_G$ ($0 \le \delta_G \le \tfrac12$). All other genotypes segregate normally at the drive locus. The loci are unlinked ($c = \tfrac12$, where $c$ is the recombination rate between them). Distortion is complete in resistance-free heterozygotes ($\delta_{rr} = \tfrac12$), and resistance is complete and dominant ($\delta_{Rr} = \delta_{RR} = 0$). Assume random union of gametes.

Let $x^*_{ar}, x^*_{aR}, x^*_{Ar}, x^*_{AR}$ be the frequencies of the four haplotypes among the gametes after transmission, before selection. Then $p_A^* = x^*_{Ar} + x^*_{AR}$ and $p_R^* = x^*_{aR} + x^*_{AR}$ are the frequencies of $A$ and $R$, and $D^* = x^*_{ar}x^*_{AR} - x^*_{aR}x^*_{Ar}$ is their linkage disequilibrium. Selection acts on gametes after transmission with multiplicative fitnesses: each $A$ multiplies fitness by $1 - s_A$ and each $R$ by $1 - s_R$ ($0 \le s_A, s_R < 1$). Let $\bar w$ be the mean fitness of the gametes after transmission. Let $p_R'$ be the frequency of $R$ after selection, at the start of the next generation.

**Lemma.** Selection after transmission gives $p_R' = \frac{p_R^*(1 - s_R)(1 - p_A^* s_A) - D^* s_A (1 - s_R)}{\bar w}$, where $\bar w = (1 - p_A^* s_A)(1 - p_R^* s_R) + D^* s_A s_R$.

## Proof sketch

The mean fitness is $\bar w = x^*_{ar} + (1 - s_A)x^*_{Ar} + (1 - s_R)x^*_{aR} + (1 - s_A)(1 - s_R)x^*_{AR}$, and $p_R' = (1 - s_R)(x^*_{aR} + (1 - s_A)x^*_{AR})/\bar w$. Substituting $x^*_{AR} = p_A^* p_R^* + D^*$ and $x^*_{aR} = p_R^* - x^*_{AR}$ gives both formulas.

## Depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Proof depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Sources

- R. Gomulkiewicz, M. L. Thies and J. J. Bull, "Evading resistance to gene drives", Genetics (2021), iyaa040, Appendix, Equations (18)–(19b), <https://doi.org/10.1093/genetics/iyaa040> (PMCID: PMC8045728).
