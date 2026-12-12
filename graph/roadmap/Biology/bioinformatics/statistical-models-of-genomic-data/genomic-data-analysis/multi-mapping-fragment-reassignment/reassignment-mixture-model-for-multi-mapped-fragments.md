# Reassignment mixture model for multi-mapped fragments

The Telescope reassignment mixture model for multi-mapped sequencing fragments is represented by the declaration-backed pages below. Together they define the data, likelihood, expectation-maximization updates and the guarantees that the former compound statement collected in one place.

## Model

- [Reassignment data for multi-mapped fragments](reassignment-data.md)
- [Ambiguity indicator of a fragment](y.md)
- [Reassignment mixture component weight](weight.md)
- [Likelihood factor of a fragment](fragment-lik.md)
- [Complete-data likelihood of the reassignment model](complete-lik.md)
- [E-step of the reassignment EM](e-step.md)
- [M-step for the fragment proportions](pi-step.md)
- [M-step for the reassignment weights](theta-step.md)
- [One iteration of the reassignment EM](em-step.md)
- [M-step objective of the reassignment EM](m-objective.md)
- [Penalized likelihood of the reassignment model](penalized-lik.md)
- [Penalized log-likelihood of the reassignment model](penalized-log-lik.md)
- [Number of fragments aligning only to a transcript](unique-count.md)

## Basic properties

- [Unique fragments do not depend on the reassignment weights](fragment-lik-of-y-eq-zero.md)
- [The complete-data likelihood marginalizes to the observed-data likelihood](sum-complete-lik-indicator.md)
- [Nonnegativity of the reassignment E-step](e-step-nonneg.md)
- [The reassignment E-step weights of a fragment sum to one](sum-e-step.md)
- [No E-step weight off the alignments](e-step-eq-zero-of-not-mem.md)
- [A uniquely aligned fragment is assigned to its transcript](e-step-eq-one-of-aligned-eq-singleton.md)
- [The fragment-proportion update is a probability vector](is-dist-pi-step.md)
- [The reassignment-weight update is a probability vector](is-dist-theta-step.md)
- [The M-step outputs lie in the simplex](is-dist-em-step.md)

## Optimization and iteration

- [The M-step maximizes the M-step objective](m-objective-le.md)
- [EM ascent for the penalized likelihood](penalized-lik-le-penalized-lik-em-step.md)
- [Logarithm of the penalized likelihood](log-penalized-lik.md)
- [EM ascent for the penalized log-likelihood](penalized-log-lik-le-penalized-log-lik-e.md)
- [Positivity of the penalized likelihood](penalized-lik-pos.md)
- [The EM iterates stay in the simplex](em-step-iterate-is-dist.md)
- [A uniquely aligned fragment stays assigned to its transcript](e-step-iterate-eq-one.md)
- [The penalized likelihood is monotone along the EM iterates](monotone-penalized-lik-iterate.md)
- [The penalized log-likelihood is monotone along the EM iterates](monotone-penalized-log-lik-iterate.md)

## Reassignment interpretation

- [Equal mapping qualities give E-step weights proportional to πⱼθⱼ](e-step-eq-of-q-eq.md)
- [Unique fragments pull up the proportion update](unique-count-add-div-le-em-step-fst.md)

## Sources

- M. L. Bendall, M. de Mulder, L. P. Iñiguez, A. Lecanda-Sánchez, M. Pérez-Losada, M. A. Ostrowski, et al., “Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression”, *PLoS Computational Biology* 15 (2019) e1006453, Methods, “Fragment reassignment mixture model” and “Parameter estimation and fragment reassignment by EM”, <https://doi.org/10.1371/journal.pcbi.1006453>.
- A. P. Dempster, N. M. Laird and D. B. Rubin, “Maximum likelihood from incomplete data via the EM algorithm”, *Journal of the Royal Statistical Society Series B* 39 (1977), pp. 1–38, <https://doi.org/10.1111/j.2517-6161.1977.tb01600.x>.
