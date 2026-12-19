# Keightley–Otto theorem: interference among deleterious mutations favours sex

In simulations of finite populations with many loci under deleterious mutation and no epistasis, Keightley and Otto found that interference among the mutations builds negative fitness-disequilibria and selects for a modifier increasing recombination, with an advantage that grows with the number of loci and does not vanish in large populations.

Let a finite population of size $N$ carry $L$ loci under deleterious mutation at genomic rate $U$ with multiplicative fitness $(1-s)^k$ for $k$ mutations ($0 < s < 1$), let crossovers occur along a chromosome of fixed map length, and let a rare modifier allele, introduced at random, change the genome-wide recombination rate by a fixed factor; selection on the modifier is measured by its fixation probability relative to a neutral allele.

**Theorem (Keightley and Otto, 2006).** Under the hypotheses above, over the parameter ranges simulated by the authors the modifier increasing recombination is fixed more often than a neutral allele, i.e. its selective advantage satisfies

$$
s_{\mathrm{mod}} > 0,
$$

the advantage increases with the number of selected loci and with $U$, and it does not decline toward zero as $N$ increases at fixed $Ns$ and $U$ within the studied range. These are numerical findings for the stated model; the mechanism is the Hill–Robertson interference among selected loci.

## Depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)

## Proof depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)
- [Hill–Robertson interference](../../selection-migration-and-transmission/interference-between-linked-selected-loci/hill-robertson-interference.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multilocus model with deleterious mutation, multiplicative fitness and recombination.
2. Drift-generated negative fitness-disequilibria among selected loci.
3. Fixation of recombination modifiers in simulations and their dependence on $L$, $U$ and $N$.

## Sources

- [P. D. Keightley and S. P. Otto, *Interference among deleterious mutations favours sex and recombination in finite populations*, Nature 443 (2006), 89–92](https://doi.org/10.1038/nature05049)
