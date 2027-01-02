# Skygrid inference across unlinked loci

Gill et al. (2013) compare skygrid estimates of effective population size as
the number of unlinked loci varies. Each locus has its own genealogy. The
piecewise-constant size can change at grid points fixed in advance, typically
equally spaced up to a cutoff beyond which the size is constant. The Gaussian
Markov random field prior on the log sizes does not depend on the genealogies.
The comparison concerns the bias of the estimates and the width of their
credible intervals.

## Depends on

- [Skygrid model and product likelihood over loci](../skygrid-multilocus-coalescent-model.md)
- [Grouping the skygrid likelihood by grid cell](../likelihood-eq-coal-constant-mul-exp.md)
- [First-order random-walk prior on the log sizes](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/random-walk-prior-density.md)

## Remarks

The source's claims beyond the statement above. In their simulations, Gill
et al. report that more loci reduce both the bias and the width of the credible
intervals (section "Simulation Studies").

## Expansion

1. Specify the cutoff, the assignment of events at grid points and the prior conventions for the simulation comparison, distinguishing the source's cell endpoints from the [right-closed grid cells](../cell-eq-iff.md).
2. Give the simulated trajectories, the numbers of loci compared and the definitions of bias and credible interval width used in the comparison.
3. Propriety of the posterior with the gamma prior on $\tau$, and the limits $\tau \to \infty$ (a constant size) and $\tau \to 0$ (independent interval estimates).

## Sources

- M. S. Gill, P. Lemey, N. R. Faria, A. Rambaut, B. Shapiro and M. A. Suchard, Improving Bayesian population dynamics inference: a coalescent-based model for multiple loci, Mol. Biol. Evol. 30 (2013), 713–724, sections "New Approaches" and "Simulation Studies". <https://doi.org/10.1093/molbev/mss265>
