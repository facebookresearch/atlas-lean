# Rosenberg's probabilities of reciprocal monophyly, paraphyly and polyphyly of gene genealogies in two species

For samples from two species that split $T$ coalescent units ago, the probability that their gene tree is reciprocally monophyletic has an explicit formula and increases to one as $T$ grows.

Let $m, n \ge 1$ and $T \gt 0$. Two species descend from a common ancestral population, and lineages coalesce at pairwise rate $1$ within each species during the time $T$ since the split and within the ancestral population before it. Let $g_{m,i}(T)$ be Tavaré's probability that $m$ lineages have $i$ ancestors after time $T$, and let $P_{\mathrm{RM}}(T)$ be the probability that the gene tree of the $m + n$ sampled genes is reciprocally monophyletic.

**Theorem (Rosenberg, 2003).** For all $m, n \ge 1$ and $T \gt 0$,

$$
P_{\mathrm{RM}}(T) = \sum_{i=1}^{m}\sum_{j=1}^{n} g_{m,i}(T)\,g_{n,j}(T)\,\frac{2}{(i+j-1)\binom{i+j}{i}}.
$$

The function $P_{\mathrm{RM}}$ is increasing in $T$ with $P_{\mathrm{RM}}(T) \to 1$ as $T \to \infty$, and analogous formulas give the probabilities of paraphyly and polyphyly.

## Depends on

- [Tavaré's formula for the number of ancestral lineages](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)
- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Proof depends on

- [Rate matrix of Kingman's partition-valued coalescent](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Generator of Kingman's block-counting process](../../ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tavaré's formula for the number of ancestral lineages in each species after time $T$.
2. Probability $2/((i+j-1)\binom{i+j}{i})$ that random joining of $i + j$ labelled lineages splits at the root into the two label classes.
3. Combination into $P_{\mathrm{RM}}$, its monotonicity in $T$ and the companion formulas for paraphyly and polyphyly.

## Sources

- [Rosenberg, *The shapes of neutral gene genealogies in two species: probabilities of monophyly, paraphyly, and polyphyly in a coalescent model*, Evolution (2003)](https://doi.org/10.1111/j.0014-3820.2003.tb00355.x)
