# Reassignment mixture model for multi-mapped fragments

Telescope's reassignment mixture model for multi-mapped fragments and the expectation-maximization algorithm that fits it comprise the data and likelihood, the E-step and M-step, their basic properties, ascent of the penalized likelihood along the iterates, and reassignment of ambiguous fragments.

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

## Remarks

The source's claims beyond the linked statements. In Methods, “Parameter estimation and fragment reassignment by EM”, it says, “We have found that providing an informative prior for the bj (--theta_prior) is recommended given the repeat content of the human genome, since large values for this parameter prevents convergence to boundary values.” It also says, “Convergence of EM algorithms to local maxima has been shown by Wu[65], and is achieved when the absolute change in parameter estimates is less than a user defined level, typically ϵ<0.001.”

The same section gives the M-step formulas

$$\hat\pi_j = \frac{\sum_{i=1}^N \mathbb E[x_{ij}] + a_j}{M + \sum_{k=0}^K a_k}, \qquad
\hat\theta_j = \frac{\sum_{i=1}^N \mathbb E[x_{ij}]y_i + b_j}{\sum_{i=1}^N y_i + \sum_{k=0}^K b_k},$$

where $M = \sum_{j=0}^K\sum_{i=1}^N \mathbb E[x_{ij}]$. The source states its E-step and M-step formulas without nonzero-denominator conditions. The linked formal normalization theorems assume the corresponding denominators are positive; the linked M-step definition pages record that Lean division gives $0$ when a denominator is $0$.

## Sources

- M. L. Bendall, M. de Mulder, L. P. Iñiguez, A. Lecanda-Sánchez, M. Pérez-Losada, M. A. Ostrowski, et al., "Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression", PLoS Computational Biology 15 (2019) e1006453, Methods, "Fragment reassignment mixture model" and "Parameter estimation and fragment reassignment by EM", <https://doi.org/10.1371/journal.pcbi.1006453> (PMC6786656).
- A. P. Dempster, N. M. Laird, D. B. Rubin, "Maximum likelihood from incomplete data via the EM algorithm", Journal of the Royal Statistical Society Series B 39 (1977) 1–38, <https://doi.org/10.1111/j.2517-6161.1977.tb01600.x>.
