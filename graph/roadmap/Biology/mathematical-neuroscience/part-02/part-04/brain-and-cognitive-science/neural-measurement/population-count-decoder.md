# Posterior odds from population spike counts

A decoder compares candidate stimuli after observing a population response. A silent neuron can change the comparison: silence is more likely under a stimulus that predicts fewer spikes.

Take two stimuli $A,B$ with positive prior weights $p_A,p_B$. Under the [independent Poisson encoding model](poisson-spike-count-encoding.md), write $a_i,b_i>0$ for channel $i$'s expected counts under the two stimuli in the same observation window. For observed counts $n_i$, the natural logarithm of the posterior odds is

$$
\log\frac{P(A\mid n)}{P(B\mid n)}
=\log\frac{p_A}{p_B}+\sum_i\left[n_i\log\frac{a_i}{b_i}-(a_i-b_i)\right].
$$

## Expansion

Statement prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

Proof prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

## Sources

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge University Press, 2014), [§11.3, Eqs. (11.13)–(11.14)](https://neuronaldynamics.epfl.ch/online/Ch11.S3.html), Bayesian inversion and MAP decoding, specialized here to the [Poisson likelihood of §10.2.1](https://neuronaldynamics.epfl.ch/online/Ch10.S2.html).
