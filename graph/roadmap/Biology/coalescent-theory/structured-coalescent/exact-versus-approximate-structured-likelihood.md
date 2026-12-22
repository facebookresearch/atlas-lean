# Exact structured-coalescent likelihood and its approximations

For a genealogy whose tips are sampled in known demes, Beerli and Felsenstein (2001) write the probability density of a genealogy $\mathcal G$ that records every coalescence and every migration event as a product over the intervals between events: for each interval, the probability that neither a migration nor a coalescence occurs during it, an exponential of minus the total event rate times its length, times the rate of the event that ends it, a migration from one deme to another or a coalescence in a deme (their Equation 3); maximum-likelihood estimation then explores such genealogies by Markov chain Monte Carlo. Müller, Rasmussen and Stadler (2017) integrate over the migration histories instead. Their exact structured coalescent (ESCO) follows the probability of every configuration of lineage locations between events by ordinary differential equations, whose number is the number of demes raised to the number of coexisting lineages. The marginal lineage states approximation (MASCO) follows only the marginal location probabilities of each lineage, which reduces the number of equations to demes times lineages but ignores correlations between lineages, while still letting the coalescent process act on the lineage states: two lineages that do not coalesce for a long time become unlikely to share a deme. The state independence approximation (SISCO) assumes in addition that lineage states evolve independently of the coalescent process between events, so their probabilities change only by migration. In their simulations, SISCO overestimates the backward migration rate out of a deme with a faster coalescence rate, whereas MASCO does not; in the unequal-sampling experiment, which also includes ESCO (the rate-asymmetry experiment does not), SISCO is biased whereas ESCO and MASCO are not.

## Depends on

- [The structured coalescent on deme-labelled partitions, with migration rates per lineage and coalescence rates per pair in the same deme](structured-coalescent-for-n-lineages-with-a-gene.md)

## Proof depends on

- [The joint law of the minimum and its index for independent exponential clocks with positive rates](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)
- [The strong Markov property at jump times of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-ctmc-path-jump-time-a.md)
- [The matrix exponential formula for the transition probabilities of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-eq.md)
- [The Kolmogorov forward equation for the matrix exponential](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-forward.md)

## Expansion

1. The product formula for the density of a genealogy with labelled migrations and coalescences given the tip locations.
2. The ESCO equations for the probability of each configuration of lineage locations between events, the update at a coalescence and the resulting genealogy likelihood with migration histories integrated out.
3. The MASCO and SISCO equations for marginal location probabilities, including the cases of asymmetric coalescence rates and unequal sampling. Both ignore correlations between lineage locations; only SISCO also ignores the effect of not coalescing on those probabilities.

## Sources

- P. Beerli and J. Felsenstein, Maximum likelihood estimation of a migration matrix and effective population sizes in n subpopulations by using a coalescent approach, Proc. Natl. Acad. Sci. USA 98 (2001), 4563–4568, Equation 3. <https://doi.org/10.1073/pnas.081068098>
- N. F. Müller, D. A. Rasmussen and T. Stadler, The structured coalescent and its approximations, Mol. Biol. Evol. 34 (2017), 2970–2981, Introduction and Results. <https://doi.org/10.1093/molbev/msx186>
