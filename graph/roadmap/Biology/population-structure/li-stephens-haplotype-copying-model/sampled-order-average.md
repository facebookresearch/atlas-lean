# Expected PAC likelihood over sampled orders

Fix $n\ge 0$, a finite nonempty haplotype set $\mathcal H$, a sample $h\in\mathcal H^n$ and the parameters of its ordered PAC likelihood $L$. For each permutation $\sigma$ of the $n$ positions write $h_\sigma=(h_{\sigma(1)},\ldots,h_{\sigma(n)})$. Draw $m\ge 1$ independent uniform permutations $\sigma_1,\ldots,\sigma_m$ from the symmetric group $S_n$, allowing repetitions.

The mean over the sampled orders has expectation equal to the full order average:

$$
\mathbb E\!\left[\frac1m\sum_{j=1}^m L(h_{\sigma_j})\right]
=\frac1{n!}\sum_{\sigma\in S_n} L(h_\sigma).
$$

Only the permutations are random. This is an equality of expectations, not a requirement that each list of draws give an exchangeable function of $h$.

## Depends on

- [Ordered haplotype likelihood from approximate conditionals](ordered-pac-likelihood.md)
- [Averaging the PAC likelihood over all orders removes order dependence](full-order-average.md)
- [Uniform distribution on a finite set](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Finite expectation](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Permutations of sample positions](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Number of permutations](../../../Combinatorics/permutations/card-perm.md)

## Proof depends on

- [Expectation of a sample mean under a product weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation-sample-mean.md)
- [The sample mean as an expectation under the empirical weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/sample-mean-eq-expectation.md), with data $\sigma\mapsto L(h_\sigma)$ indexed by all $n!$ permutations and weight $1/n!$ on each.

## Sources

- N. Li and M. Stephens, [*Modeling Linkage Disequilibrium and Identifying Recombination Hotspots Using Single-Nucleotide Polymorphism Data*](https://stephenslab.uchicago.edu/assets/papers/Li2003.pdf), *Genetics* **165** (2003), 2213–2233, right column of p. 2216, for the use of arithmetic averages over random orders, usually 20. The independent uniform sampling convention here is explicit.
- [Expectation of a sample mean under a product weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation-sample-mean.md), `MathlibExt.Probability.FiniteProbability.expectation_sampleMean`, with the uniform weight on $S_n$ and the function $\sigma\mapsto L(h_\sigma)$, for the expectation identity.
