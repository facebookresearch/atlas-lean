# Posterior odds from population spike counts

Take two stimuli $A,B$ with positive prior weights $p_A,p_B$. Under the [independent Poisson encoding model](poisson-spike-count-encoding.md), write $a_i,b_i>0$ for channel $i$'s expected counts under the two stimuli in the same observation window. For an observed vector $n$ of natural-number counts (zeros allowed) on a finite, possibly empty, set of channels, let $L_A$ and $L_B$ be the probabilities of observing exactly $n$ under the two stimuli, and let $w_A = p_A L_A/(p_A L_A + p_B L_B)$ and $w_B = p_B L_B/(p_A L_A + p_B L_B)$. Then, with $\log$ the natural logarithm,

$$
\log\frac{w_A}{w_B}
=\log\frac{p_A}{p_B}+\sum_i\left[n_i\log\frac{a_i}{b_i}-(a_i-b_i)\right].
$$

## Expansion

Statement prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

Proof prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

## Sources

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge University Press, 2014), [§11.3, Eqs. (11.13)–(11.14)](https://neuronaldynamics.epfl.ch/online/Ch11.S3.html), Bayesian inversion and MAP decoding, specialized here to the [Poisson likelihood of §10.2.1](https://neuronaldynamics.epfl.ch/online/Ch10.S2.html).
