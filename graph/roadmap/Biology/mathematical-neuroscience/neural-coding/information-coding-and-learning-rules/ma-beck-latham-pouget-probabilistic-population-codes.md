# Ma-Beck-Latham-Pouget probabilistic population codes

If neural variability belongs to an exponential family with linear sufficient statistics (Poisson-like noise), the posterior over the stimulus is encoded linearly, and summing two populations' activities implements exact Bayesian cue combination.

Let $r \in \mathbb{N}^n$ be population responses with $p(r \mid s, g) = \phi(r, g) \exp\big(h(s) \cdot r\big)$ for a stimulus $s$, a nuisance gain $g$, a kernel vector $h(s) \in \mathbb{R}^n$ independent of $g$, and a positive function $\phi$; let $r_1, r_2$ be conditionally independent responses to cues of the same $s$ with the same $h$, and let the prior on $s$ be flat.

**Theorem (Ma, Beck, Latham and Pouget, 2006).** Under the hypotheses above, the posterior satisfies $p(s \mid r) \propto \exp(h(s) \cdot r)$ independently of $g$, and

$$
p(s \mid r_1, r_2) = p(s \mid r_1 + r_2) ,
$$

so optimal Bayesian combination of the two cues is the linear operation $r_3 = r_1 + r_2$; conversely, if summing activities is optimal for all gains, the response distributions must be Poisson-like with a gain-independent kernel $h$.

## Depends on

None.

## Proof depends on

- [Exponential interarrivals give a Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process-count.md)
- [Bayes' theorem for a linear-Gaussian observation](../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Poisson-like exponential family of neural variability and gain invariance of the posterior.
2. Exact Bayesian cue combination by summing activities.
3. Converse: optimality of linear combination forces the Poisson-like form.

## Sources

- [W. J. Ma, J. M. Beck, P. E. Latham and A. Pouget, *Bayesian inference with probabilistic population codes*, Nat. Neurosci. 9 (2006), 1432-1438](https://doi.org/10.1038/nn1790)
