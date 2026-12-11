# Integrating over topologies with the column's own weights

When the topologies are weighted
by the column `d` itself, a single site, and the column has nonzero likelihood on every topology,
the topological empirical Bayes posterior of state `a` is the sum over the topologies `t` of the
prior weight of `t` times `π a` times the likelihood of `d` given state `a` at the root of `t`,
divided by the same sum over the topologies and all states.

Source's version: the source states that its Eq. (2) is equivalent to Eq. (3), with a proof in its
supplementary note 1 (not read).

## Sources

- V. Hanson-Smith, B. Kolaczkowski and J. W. Thornton, *Robustness of ancestral sequence reconstruction to phylogenetic uncertainty*, Mol. Biol. Evol. 27(9) (2010), 1988–1999, Eqs. (2) and (3); the source gives Eq. (3) as the form used by Huelsenbeck and Bollback (2001) and Pagel et al. (2004) (not read).
