# Brunel-Hakim-Isope-Nadal-Barbour silent synapses at capacity of a sign-constrained perceptron

A perceptron with nonnegative (excitatory) weights storing random associations has capacity one at zero margin, half the unconstrained value, and at capacity more than half of its synapses are silent: optimal storage forces a large fraction of zero weights.

Let $p = \alpha N$ random input patterns $x^\mu \in \{0, 1\}^N$ with coding level $f \in (0,1)$ and random binary outputs $y^\mu$ be stored by a threshold unit $y = \Theta(\sum_i w_i x_i - \theta)$ with weights constrained to $w_i \ge 0$, requiring each association to hold with robustness margin $\kappa \ge 0$ in units of the weight norm, in the limit $N \to \infty$.

**Theorem (Brunel, Hakim, Isope, Nadal and Barbour, 2004).** Under the hypotheses above, the maximal load $\alpha_c(\kappa)$ is given by a Gardner-type variational formula, with

$$
\alpha_c(0) = 1 ,
$$

and at $\alpha = \alpha_c(\kappa)$ the distribution of optimal weights is a delta function at zero carrying a fraction larger than one half of all synapses, plus a truncated Gaussian on $w > 0$; the silent fraction increases with $\kappa$. This explains the large proportion of silent parallel-fibre to Purkinje-cell synapses as a consequence of optimal storage.

## Depends on

None.

## Proof depends on

- [Cover–Gardner optimal storage capacity of a spherical perceptron storing binary patterns](../../hopfield-networks/hopfield-energy-and-capacity/gardner-perceptron-storage-capacity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Gardner volume of sign-constrained weights and its replica-symmetric evaluation.
2. Capacity alpha_c(kappa) and its value one at zero margin.
3. Weight distribution at capacity and the silent-synapse fraction.

## Sources

- [N. Brunel, V. Hakim, P. Isope, J.-P. Nadal and B. Barbour, *Optimal information storage and the distribution of synaptic weights: perceptron versus Purkinje cell*, Neuron 43 (2004), 745-757](https://doi.org/10.1016/j.neuron.2004.08.023)
