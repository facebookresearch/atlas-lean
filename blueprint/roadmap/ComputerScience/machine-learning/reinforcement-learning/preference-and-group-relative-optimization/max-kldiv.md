# Maximal Kullback–Leibler divergence between two stochastic policies

For stochastic
policies $\pi$ and $\tilde\pi$ with states in a set $S$ and actions in a finite set $A$, with a
σ-algebra in which every singleton is measurable, the maximal Kullback–Leibler divergence is the
value in $[0, \infty]$

$$D^{\max}_{\mathrm{KL}}(\pi, \tilde\pi) = \sup_{s \in S} \mathrm{KL}(\pi(\cdot \mid s) \,\|\,
\tilde\pi(\cdot \mid s)),$$

where $\mathrm{KL}$ is Mathlib's Kullback–Leibler divergence `klDiv`, with the natural logarithm,
of the laws (`stdSimplexMeasure`) of the two action distributions, and the supremum over an empty
set of states is $0$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 3, which defines $D^{\max}_{\mathrm{KL}}(\pi, \tilde\pi) = \max_s D_{\mathrm{KL}}(\pi(\cdot \mid s) \,\|\, \tilde\pi(\cdot \mid s))$.
