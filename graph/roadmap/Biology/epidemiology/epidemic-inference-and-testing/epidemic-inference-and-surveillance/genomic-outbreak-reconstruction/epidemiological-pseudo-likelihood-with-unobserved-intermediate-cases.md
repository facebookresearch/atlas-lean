# Epidemiological pseudo-likelihood with unobserved intermediate cases

Keep the setting of the [genetic pseudo-likelihood](genetic-pseudo-likelihood-of-a-transmission-ancestry.md): $\alpha_i$ is the closest sampled ancestor of case $i$ (none for a case without one) and $\kappa_i \ge 1$ the number of generations separating them. Let $t_i$ be the integer collection date of case $i$, $T^{\mathrm{inf}}_i$ its (unobserved, augmented) integer infection date, $f$ the distribution of the delay from infection to collection, $w$ the generation-time distribution and $w^{(\kappa)} = w * \cdots * w$ its [$\kappa$-fold discrete convolution](generation-density.md), and $\pi$ the probability that a case is sampled. The epidemiological pseudo-likelihood of a case $i$ with a sampled ancestor is

$$\Omega^{2}_i = f\bigl(t_i - T^{\mathrm{inf}}_i\bigr) \; w^{(\kappa_i)}\bigl(T^{\mathrm{inf}}_i - T^{\mathrm{inf}}_{\alpha_i}\bigr) \; \pi (1 - \pi)^{\kappa_i - 1},$$

where the last factor is the negative-binomial probability $\mathrm{NB}(1 \mid \kappa_i - 1, \pi)$ of one sampled case after $\kappa_i - 1$ unsampled ones (a geometric law); a case without a sampled ancestor, such as the index case, contributes only its collection-delay term $f(t_i - T^{\mathrm{inf}}_i)$.

## Related topics

- [Case Factor](case-factor.md) and [Full Pseudo Likelihood](full-pseudo-likelihood.md): each case contributes its [genetic pseudo-likelihood](genetic-pseudo-likelihood-of-a-transmission-ancestry.md) times $\Omega^2_i$, a case without a sampled ancestor only its collection-delay term, and the full pseudo-likelihood is the product $\prod_i \Omega^{1}_i \, \Omega^{2}_i$ over all cases.
- [Joint Posterior](joint-posterior.md) and [Factorization of the epidemiological pseudo-likelihood and its posterior](epidemiological-pseudo-likelihood.md): the joint posterior of ancestries, generation numbers, infection dates, $\mu$ and $\pi$ is the prior weighted by the full pseudo-likelihood, divided by its evidence.

## Sources

- Jombart T, Cori A, Didelot X, Cauchemez S, Fraser C, Ferguson N. Bayesian reconstruction of disease outbreaks by combining epidemiologic and genomic data. *PLoS Computational Biology* 10:e1003457 (2014), Methods, "Posterior distribution and full likelihood", "Genetic pseudo-likelihood" and "Epidemiological pseudo-likelihood", equations (3)–(7); the definition above is Eq. (7), the case without a sampled ancestor following the source's first-case term $p(t_1 \mid T_1^{\mathrm{inf}})$ in Eq. (3). DOI <https://doi.org/10.1371/journal.pcbi.1003457>. PMCID PMC3900386.
