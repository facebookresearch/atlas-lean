# Kondrashov's deterministic mutation threshold theorem for sex

This node covers A. S. Kondrashov's deterministic mutation hypothesis theorem (1982, 1988) establishing conditions under which sexual reproduction and recombination overcome the two-fold cost of sex in an infinite population under deleterious mutation and synergistic epistasis. Let the genomic deleterious mutation rate per generation be $U$ (Poisson new mutations per genome) and suppose fitness $w(k)$ is a strictly log-concave (synergistically epistatic) decreasing function of the mutation count $k$, with truncation selection ($w(k) = 1$ for $k < k_c$, $w(k) = 0$ for $k \ge k_c$) as the extremal benchmark. In an infinite asexual population, equilibrium mean fitness equals $e^{-U}$ (independent of the form of $w(k)$ by the Haldane–Muller principle). Under free recombination and truncation selection, sexual reproduction increases the variance in mutation load before selection, raising sexual mean fitness strictly above $e^{-U}$ and overcoming a two-fold demographic cost of males whenever $U$ exceeds a threshold of order $U > 1$ (specifically $U > 2\ln 2$ in the large-$k_c$ truncation limit, or $U > 1$ under strong synergistic epistasis).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Infinite-population asexual mutation–selection balance for arbitrary decreasing fitness $w(k)$ proving equilibrium mean fitness $\bar{w}_{\mathrm{asex}} = e^{-U}$ (Kimura–Maruyama).
2. Sexual free-recombination mutation–selection recursion under truncation selection $w(k) = 1_{k < k_c}$ and exact asymptotic computation of $\bar{w}_{\mathrm{sex}}$ as a function of $U$ and $k_c$.
3. Proof of the threshold $U_c$ above which $\bar{w}_{\mathrm{sex}} > 2\,\bar{w}_{\mathrm{asex}}$, showing how synergistic epistasis (log-concavity of $w$) is necessary for sexual advantage over asexuality.

## Sources

- A. S. Kondrashov, "Deleterious mutations and the evolution of sexual reproduction", *Nature* 336 (1988), 435–440.
- A. S. Kondrashov, "Selection against harmful mutations in large sexual and asexual populations", *Genetics Research* 40 (1982), 325–332.
