# Ordered haplotype likelihood from approximate conditionals

Let $\mathcal H$ be a finite nonempty set of haplotypes. Fix the sample size $n\ge 0$ and the parameter values at which to evaluate the likelihood. For each $0\le k<n$ and every ordered history $(h_1,\ldots,h_k)\in\mathcal H^k$, specify a probability mass function $q_k(\cdot\mid h_1,\ldots,h_k)$ on $\mathcal H$. This includes histories of zero probability. For a nonempty sample, $q_0$ is the separately chosen distribution of the first haplotype.

The product of approximate conditionals (PAC) assigns the following likelihood to the ordered sample $h=(h_1,\ldots,h_n)$:

$$
L(h)=\prod_{k=0}^{n-1} q_k(h_{k+1}\mid h_1,\ldots,h_k).
$$

The empty product is $L(\varnothing)=1$. Parameters may depend on $n$ but stay fixed as $h$ varies. No exchangeability is required. When specifying a chain for all history lengths, use any probability laws beyond the required prefix.

## Depends on

- [Chain of conditional distributions](../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/chain.md)
- [Joint distribution of a chain](../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/joint.md)

## Sources

- N. Li and M. Stephens, [*Modeling Linkage Disequilibrium and Identifying Recombination Hotspots Using Single-Nucleotide Polymorphism Data*](https://stephenslab.uchicago.edu/assets/papers/Li2003.pdf), *Genetics* **165** (2003), 2213–2233, equations (1)–(3), p. 2215, and Appendix A, p. 2231, for the first haplotype.
- The finite-chain convention, including the empty sample, is that of the [joint distribution](../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/joint.md) and its [product formula](../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/joint-eq-prod.md).
