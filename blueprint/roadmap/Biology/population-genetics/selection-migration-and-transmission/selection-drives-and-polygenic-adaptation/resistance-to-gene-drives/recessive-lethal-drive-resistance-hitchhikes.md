# Recessive lethal drive: resistance hitchhikes

This page asks how the frequency of a perfect, dominant resistance allele at an unlinked locus changes when the gene drive is a recessive lethal, so that selection acts on diploid zygotes instead of gametes.

Take the two-locus drive/resistance model of [the transmission identities](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md). It has a drive locus with drive allele $A$ and drive-susceptible allele $a$, and a resistance locus with resistance allele $R$ and resistance-free allele $r$. A drive heterozygote $Aa$ with resistance genotype $G$ ($G = rr, Rr, RR$) transmits $A$ to a fraction $\tfrac12 + \delta_G$ of its gametes and $a$ to the remaining $\tfrac12 - \delta_G$ ($0 \le \delta_G \le \tfrac12$). All other genotypes segregate normally at the drive locus. The loci are unlinked ($c = \tfrac12$, where $c$ is the recombination rate between them). Distortion is complete in resistance-free heterozygotes ($\delta_{rr} = \tfrac12$), and resistance is perfect and dominant ($\delta_{Rr} = \delta_{RR} = 0$).

Zygotes form by random union of gametes whose haplotype frequencies are $x_{ar}, x_{aR}, x_{Ar}, x_{AR}$. Write $p_A = x_{Ar} + x_{AR}$ and $p_R = x_{aR} + x_{AR}$ for the frequencies of $A$ and $R$, and $D = x_{ar}x_{AR} - x_{aR}x_{Ar}$ for their disequilibrium; $D < 0$ means that $a$ and $R$ occur together more often than at random. Let $\bar w$ be the fraction of zygotes that survive. Let $p_R^{\#}$ be the frequency of $R$ among the survivors, and let $p_R^*$ be its frequency among the gametes the survivors transmit.

**Theorem.** For a recessive lethal drive (zygotes $AA$ die before meiosis, $\bar w = 1 - p_A^2$), the survivors have $p_R^{\#} = p_R - D p_A / \bar w$, and with perfect dominant resistance transmission leaves this unchanged, $p_R^* = p_R^{\#}$. So the frequency of resistance changes only through its disequilibrium with the drive locus: nonallelic resistance spreads only by genetic hitchhiking with $a$.

## Proof sketch

The dead $AA$ zygotes carry $R$ at frequency $p_A x_{AR}$ of all genes, so $p_R^{\#} = (p_R - p_A x_{AR})/(1 - p_A^2) = p_R - p_A D/(1 - p_A^2)$, using $x_{AR} = p_A p_R + D$. With $\delta_{Rr} = \delta_{RR} = 0$, every genotype that carries $R$ segregates normally, and the distorting $Aa\,rr$ diploids transmit no $R$. Transmission therefore does not change the frequency of $R$.

## Depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Proof depends on

- [Transmission identities for a drive locus with a resistance modifier](transmission-identities-for-a-drive-locus-with-a-resistance-modifier.md)

## Sources

- R. Gomulkiewicz, M. L. Thies and J. J. Bull, "Evading resistance to gene drives", Genetics (2021), iyaa040, Appendix Equations (24) and (27), <https://doi.org/10.1093/genetics/iyaa040> (PMCID: PMC8045728).
