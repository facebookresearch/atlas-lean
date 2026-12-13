# Kondrashov's deterministic mutation threshold theorem for sex

This node covers A. S. Kondrashov's deterministic mutation hypothesis (1982, 1988): in an infinite population, selection against deleterious mutations is more efficient with sex and free recombination than without, and under strong synergistic epistasis this can outweigh the two-fold cost of sex. Let new deleterious mutations arise as a Poisson($U$) number per genome per generation, and let a genome carrying $k$ mutations have fitness $w(k)$.

1. (Asexual load; Kimura and Maruyama 1966) In an infinite asexual population at mutation–selection equilibrium whose mutation-free class persists, with $w(0) = 1$ (so no Muller's ratchet, which needs a finite population), the equilibrium mean fitness is $\bar w_{\mathrm{asex}} = e^{-U}$, whatever the form of $w$. More generally, if the least-loaded class present at equilibrium carries $m$ mutations, $\bar w_{\mathrm{asex}} = w(m)\, e^{-U}$.
2. (Truncation selection with free recombination) Take the extreme of synergistic epistasis, truncation selection $w(k) = 1$ for $k < k_c$ and $w(k) = 0$ for $k \ge k_c$, and model free recombination by the Poisson approximation (as Kimura and Maruyama 1966 do for free recombination): zygote loads are Poisson($\nu$), survivors' offspring inherit a Poisson load with the survivors' mean and receive Poisson($U$) new mutations, and at equilibrium $\nu = \mathbb{E}[K \mid K < k_c] + U$ for $K \sim$ Poisson($\nu$). An equilibrium exists for every $k_c \ge 1$, and at every equilibrium the sexual mean fitness is

    $$
    \bar w_{\mathrm{sex}} = \mathbb{P}(K < k_c) = \frac{\nu}{U}\, e^{-\nu} \frac{\nu^{k_c - 1}}{(k_c - 1)!} < 1, \qquad \bar w_{\mathrm{sex}} \to 1 \quad (k_c \to \infty).
    $$

3. (Threshold) Hence sex overcomes the two-fold cost, $\bar w_{\mathrm{sex}} > 2 \bar w_{\mathrm{asex}} = 2 e^{-U}$, for all sufficiently large $k_c$ when $U > \ln 2$, and at no equilibrium when $U \le \ln 2$.

Kondrashov (1982) argued that selection eliminates deleterious mutations more efficiently in a large sexual population than in a similar asexual one, and Kondrashov (1988) concludes that this may account for the evolution of sex if $U$ exceeds about $1$. The threshold $U > \ln 2$ in item 3 is the large-$k_c$ consequence of items 1 and 2.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Infinite-population asexual mutation–selection balance for an arbitrary fitness function $w(k)$, proving $\bar{w}_{\mathrm{asex}} = w(m)\, e^{-U}$ for the least-loaded class $m$ (Kimura–Maruyama), hence $e^{-U}$ when $w(0) = 1$ and the mutation-free class persists.
2. Sexual free-recombination mutation–selection equilibrium under truncation selection $w(k) = 1_{k < k_c}$ in the Poisson model: existence, the identity $\bar{w}_{\mathrm{sex}} = \nu\, e^{-\nu} \nu^{k_c - 1}/((k_c - 1)!\, U)$, and $\bar{w}_{\mathrm{sex}} \to 1$ as $k_c \to \infty$.
3. The threshold: $\bar{w}_{\mathrm{sex}} > 2\, \bar{w}_{\mathrm{asex}}$ for all large $k_c$ when $U > \ln 2$, and never when $U \le \ln 2$.

## Sources

- A. S. Kondrashov, "Deleterious mutations and the evolution of sexual reproduction", *Nature* 336 (1988), 435–440.
- A. S. Kondrashov, "Selection against harmful mutations in large sexual and asexual populations", *Genetical Research* 40 (1982), 325–332.
- M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness", *Genetics* 54 (1966), 1337–1351 (asexual equilibrium load $1 - e^{-U}$, infinite population).
