# Costless resistance spreads only by hitchhiking

This page asks how a resistance allele with no fitness cost, at a locus that is not allelic to a gene drive, can rise in frequency when the drive allele lowers the fitness of the gametes that carry it.

Take the two-locus drive/resistance model of [the transmission identities](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md). It has a drive locus with drive allele $A$ and drive-susceptible allele $a$, and a resistance locus with resistance allele $R$ and resistance-free allele $r$. A drive heterozygote $Aa$ with resistance genotype $G$ ($G = rr, Rr, RR$) transmits $A$ to a fraction $\tfrac12 + \delta_G$ of its gametes and $a$ to the remaining $\tfrac12 - \delta_G$ ($0 \le \delta_G \le \tfrac12$). All other genotypes segregate normally at the drive locus. The loci are unlinked ($c = \tfrac12$, where $c$ is the recombination rate between them). Distortion is complete in resistance-free heterozygotes ($\delta_{rr} = \tfrac12$), and resistance is complete and dominant ($\delta_{Rr} = \delta_{RR} = 0$). Assume random union of gametes.

Let $p_R$ be the frequency of $R$ at the start of a generation. Let $x^*_{ar}, x^*_{aR}, x^*_{Ar}, x^*_{AR}$ be the haplotype frequencies among the gametes after transmission, before selection. Then $p_A^* = x^*_{Ar} + x^*_{AR}$ and $p_R^* = x^*_{aR} + x^*_{AR}$ are the frequencies of $A$ and $R$, and $D^* = x^*_{ar}x^*_{AR} - x^*_{aR}x^*_{Ar}$; $D^* < 0$ means that $a$ and $R$ occur together more often than at random. Selection acts on gametes after transmission with multiplicative fitnesses: each $A$ multiplies fitness by $1 - s_A$ ($0 \le s_A < 1$) and each $R$ by $1 - s_R$. Let $\bar w$ be the mean fitness of the gametes after transmission, and let $p_R'$ be the frequency of $R$ after selection, at the start of the next generation.

**Theorem.** For costless resistance ($s_R = 0$), $p_R' = p_R - \frac{s_A}{\bar w}\, D^*$ with $\bar w = 1 - p_A^* s_A$. For $s_A > 0$, costless resistance increases exactly when $D^* < 0$ (if $s_A = 0$ its frequency does not change). That is, it increases when it is associated with the drive-susceptible allele $a$, which enjoys the fitness advantage $s_A$ over $A$: nonallelic resistance spreads only by genetic hitchhiking with $a$.

## Proof sketch

Under gametic selection with $s_R = 0$, the $R$ frequency among survivors is $(x_{aR}^* + (1 - s_A) x_{AR}^*)/\bar w$. Substituting $x_{AR}^* = p_A^* p_R^* + D^*$ gives $p_R^* - s_A D^*/\bar w$. Transmission leaves $p_R^* = p_R$.

## Depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)
- [Distortion leaves resistance frequency unchanged](distortion-leaves-resistance-frequency-unchanged.md)
- [Resistance frequency under gametic selection](resistance-frequency-under-gametic-selection.md)

## Proof depends on

- [Distortion leaves resistance frequency unchanged](distortion-leaves-resistance-frequency-unchanged.md)
- [Resistance frequency under gametic selection](resistance-frequency-under-gametic-selection.md)

## Sources

- R. Gomulkiewicz, M. L. Thies and J. J. Bull, "Evading resistance to gene drives", Genetics (2021), iyaa040, Equation (6), and the remark after Appendix Equation (19b) that (19) then reduces to (2) and (6), <https://doi.org/10.1093/genetics/iyaa040> (PMCID: PMC8045728).
