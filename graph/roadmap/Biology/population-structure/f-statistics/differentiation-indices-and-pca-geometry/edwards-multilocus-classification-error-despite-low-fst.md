# Edwards's theorem that multilocus classification error vanishes despite low per-locus differentiation

Even when each locus differs little between two populations, the error of classifying an individual from many independent loci decreases exponentially in the number of loci.

Let two populations $A$ and $B$ have genotype distributions $p_l$ and $q_l$ at independent loci $l = 1,\dots,L$, and classify an individual drawn with prior probabilities $1/2$ from $A$ or $B$ by the likelihood-ratio (Bayes) rule. Let $\rho_l = \sum_g\sqrt{p_l(g)q_l(g)} \le 1$ be the Bhattacharyya coefficient of locus $l$, with $\rho_l \lt 1$ whenever $p_l \ne q_l$.

**Theorem (Edwards, 2003).** The probability of misclassification satisfies

$$
P_{\mathrm{err}} \le \frac12\prod_{l=1}^{L}\rho_l,
$$

so if $\rho_l \le \rho \lt 1$ for all $l$ the error is at most $\rho^L/2$ and tends to zero exponentially in $L$, however small the per-locus differentiation. Hence the small fraction of variance between populations at each locus (low $F_{ST}$) does not imply that populations cannot be distinguished from multilocus genotypes.

## Depends on

- [The Bhattacharyya coefficient](../../../../Probability/convergence-of-measures/total-variation-and-couplings-on-finite-spaces/bhattacharyya-coeff.md)
- [Fixation index of equally weighted subpopulations](../../wright-s-f-statistics/fst.md)

## Proof depends on

- [Bhattacharyya pairwise error bound](../../../../InformationTheory/information-inequalities/hypothesis-testing-hashing-and-typicality/pairwise-error-le.md)
- [Tensorization of the Bhattacharyya coefficient and Hellinger bounds on product distances](../../../../InformationTheory/information-inequalities/renyi-chi-square-and-hockey-stick-divergences/bhattacharyya-tensorization-and-hellinger-bounds.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bayes classification of an individual from independent multilocus genotypes.
2. Bhattacharyya bound on the Bayes error and its factorisation over independent loci.
3. Exponential decay in the number of loci and the contrast with per-locus apportionment of variance.

## Sources

- [Edwards, *Human genetic diversity: Lewontin's fallacy*, BioEssays (2003)](https://doi.org/10.1002/bies.10315)
