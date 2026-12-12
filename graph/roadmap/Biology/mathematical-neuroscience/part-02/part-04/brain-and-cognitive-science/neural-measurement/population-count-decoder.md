# Posterior odds from population spike counts

A decoder compares candidate stimuli after observing a population response. A silent neuron can change the comparison: silence is more likely under a stimulus that predicts fewer spikes.

Take two stimuli $A,B$ with positive prior probabilities $p_A,p_B$. Under the [independent Poisson encoding model](poisson-spike-count-encoding.md), write $a_i,b_i>0$ for channel $i$'s expected counts under the two stimuli in the same observation window. For observed counts $n_i$, the natural logarithm of the posterior odds is

$$
\log\frac{P(A\mid n)}{P(B\mid n)}
=\log\frac{p_A}{p_B}+\sum_i\left[n_i\log\frac{a_i}{b_i}-(a_i-b_i)\right].
$$

**Derivation.** Multiply the prior odds by the ratio of the two joint count probabilities. Each factorial cancels. Under equal misclassification costs a positive score selects $A$, a negative score selects $B$, and at zero either decision minimizes posterior error.

**Example.** For equal priors, one channel with means $4$ and $1$ gives a score $n\log 4-3$. Zero spikes favor $B$, as do two spikes; three spikes favor $A$. Dropping the expected-count term would erase this threshold.

*Formalization note.* The Lean theorem takes the priors $p_A,p_B$ as arbitrary positive reals that need not sum to one and does not assume the two stimuli are exhaustive: the posterior odds are those of the two weighted likelihoods normalized within the pair. It states only the log-odds identity; the decision rule under equal misclassification costs and the worked example are not part of the Lean statement.

## Expansion

Statement prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

Proof prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

## Sources

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge University Press, 2014), [§11.3, Eqs. (11.13)–(11.14)](https://neuronaldynamics.epfl.ch/online/Ch11.S3.html), Bayesian inversion and MAP decoding, specialized here to the [Poisson likelihood of §10.2.1](https://neuronaldynamics.epfl.ch/online/Ch10.S2.html).
