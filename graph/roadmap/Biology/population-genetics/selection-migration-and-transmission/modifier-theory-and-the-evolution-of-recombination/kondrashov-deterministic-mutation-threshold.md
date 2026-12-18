# Kondrashov's deterministic mutation hypothesis for sex

This node covers A. S. Kondrashov's deterministic mutation hypothesis (1982, 1988): in an infinite population, selection against deleterious mutations is more efficient with sex and free recombination than without, and under strong synergistic epistasis this can outweigh the two-fold cost of sex. Let new deleterious mutations arise as a Poisson($U$) number per genome per generation, and let a genome carrying $k$ mutations have fitness $w(k)$.

1. (Asexual load; Kimura and Maruyama 1966) In an infinite asexual population at mutation–selection equilibrium whose mutation-free class persists, with $w(0) = 1$ (so no Muller's ratchet, which needs a finite population), the equilibrium mean fitness is $\bar w_{\mathrm{asex}} = e^{-U}$, whatever the form of $w$. More generally, if the least-loaded class present at equilibrium carries $m$ mutations, $\bar w_{\mathrm{asex}} = w(m)\, e^{-U}$.
2. (Synergistic epistasis and truncation selection; Kondrashov 1982; Kondrashov 1988, Abstract) Under synergistic epistasis—most strongly under truncation selection with $k_c \ge 2$ ($w(k) = 1$ for $k < k_c$ and $w(k) = 0$ for $k \ge k_c$; at $k_c = 1$ only mutation-free genomes survive and both modes give $\bar w = e^{-U}$)—free recombination restores variance in mutation load each generation, so selection eliminates deleterious mutations in groups rather than singly and, in Kondrashov's computations, raises the equilibrium sexual mean fitness $\bar w_{\mathrm{sex}}$ above $\bar w_{\mathrm{asex}}$. Kondrashov (1988, Abstract) concludes that when the deleterious genomic mutation rate $U$ exceeds $1$, this greater efficiency of selection in sexual populations may overcome the two-fold cost of sex.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Infinite-population asexual mutation–selection balance for an arbitrary fitness function $w(k)$, proving $\bar{w}_{\mathrm{asex}} = w(m)\, e^{-U}$ for the least-loaded class $m$ (Kimura–Maruyama 1966), hence $e^{-U}$ when $w(0) = 1$ and the mutation-free class persists.
2. Formulation of Kondrashov's infinite-population sexual mutation–selection model with free recombination under synergistic epistasis and truncation selection $w(k) = 1_{k < k_c}$.
3. Comparison of equilibrium mutational loads in sexual versus asexual populations under truncation selection and conditions under which the sexual fitness advantage exceeds the two-fold cost of sex (Kondrashov 1982, 1988).

## Sources

- A. S. Kondrashov, "Deleterious mutations and the evolution of sexual reproduction", *Nature* 336 (1988), 435–440. <https://doi.org/10.1038/336435a0>
- A. S. Kondrashov, "Selection against harmful mutations in large sexual and asexual populations", *Genetical Research* 40 (1982), 325–332.
- M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness", *Genetics* 54 (1966), 1337–1351 (asexual equilibrium load $1 - e^{-U}$, infinite population).
