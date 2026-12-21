# Neutral diversity at fixed origin flux

The comparison concerns two quantities at a neutral site: the expected
number of mutations born in one generation that eventually fix, and the
probability that two distinct copies sampled uniformly without replacement
in one generation carry different alleles.

The target is a model in which selection at linked sites changes this
pairwise diversity while the expected origin flux stays equal to the same
per-copy mutation rate $u$ in both regimes.

## Depends on

- [Genealogy of a neutral site under linked selection](neutral-fixation-under-linked-selection.md)

## Proof depends on

- [Expected origin flux of neutral fixers under linked selection](neutral-origin-flux-under-linked-selection.md)

## Expansion

Specify a reproduction and mutation model with and without selection at
linked sites. Fix the sampling generation, with at least two copies, or
specify a stationary sampling law. Establish the flux identity and the
strict diversity comparison in that same model. The ancestor partition
alone is not a comparison of two sampled lineages.

For comparison, the [diversity model for background selection and recurrent sweeps](../../../../detecting-selection/selective-sweeps/neutral-diversity-under-background-selection-and-recurrent-sweeps.md)
gives an approximation, not an exact joint statement about flux and diversity.

## Sources

- Background: [R. Lanfear, H. Kokko and A. Eyre-Walker, *Population size and the rate of evolution*, Trends in Ecology and Evolution (2014)][lanfear2014population] (not read; unverified).
- Background: [B. Charlesworth, *Fundamental concepts in genetics: effective population size and patterns of molecular evolution and variation*, Nature Reviews Genetics (2009)][charlesworth2009effective] (not read; unverified).

[lanfear2014population]: https://pubmed.ncbi.nlm.nih.gov/24148292/
[charlesworth2009effective]: https://pubmed.ncbi.nlm.nih.gov/19204717/
