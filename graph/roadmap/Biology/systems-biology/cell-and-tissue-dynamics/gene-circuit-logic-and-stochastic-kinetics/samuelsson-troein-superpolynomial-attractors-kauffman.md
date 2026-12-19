# Samuelsson-Troein theorem: the mean number of attractors of critical Kauffman networks grows faster than any power of n

The mean number of attractors of critical random Boolean networks, with two inputs per node and uniformly random update functions, grows faster than any power of the number of nodes.

Let a Kauffman network on $n$ nodes have each node choose $K=2$ input nodes uniformly at random and a Boolean update function uniformly at random among the $16$ functions of two variables, with synchronous updating $x\mapsto f(x)$ on $\{0,1\}^n$. An attractor is a cycle of this deterministic map, and let $\bar C(n)$ be the expected number of attractors.

**Theorem (Samuelsson and Troein, 2003).** Under the hypotheses above, the expected number of attractors grows faster than any polynomial in $n$:

$$
\lim_{n\to\infty}\frac{\bar C(n)}{n^{a}}=\infty\qquad\text{for every}\ a>0 .
$$

The proof computes expected numbers of cycles of each length by summing over states and relevant nodes; it refuted the earlier belief that attractor counts in critical networks scale like $\sqrt n$.

## Depends on

- [Is Attractor](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/time-delay-boolean-networks/asynchronous-boolean-network-dynamics/attractors-of-boolean-state-transition-graphs/is-attractor.md)

## Proof depends on

- [Is Attractor](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/time-delay-boolean-networks/asynchronous-boolean-network-dynamics/attractors-of-boolean-state-transition-graphs/is-attractor.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kauffman random Boolean networks at the critical connectivity $K=2$.
2. Expected number of cycles of length $L$ as a sum over state sequences and network realizations.
3. Asymptotic analysis of the dominant contributions from relevant nodes.
4. Superpolynomial lower bound on the mean attractor count.

## Sources

- [B. Samuelsson and C. Troein, *Superpolynomial growth in the number of attractors in Kauffman networks*, Physical Review Letters 90(9) (2003), 098701.](https://doi.org/10.1103/PhysRevLett.90.098701)
