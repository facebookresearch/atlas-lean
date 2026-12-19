# PAC-A can depend on the order of haplotypes

There exist a sample size $n\ge 2$, a number of biallelic sites $\ell\ge 1$, a first-haplotype law independent of the recombination parameters and nonnegative scaled distances between successive sites for which the ordered PAC-A law $L$ is not exchangeable. That is, for some $h\in(\{0,1\}^{\ell})^n$ and some permutation $\sigma$ of $\{1,\ldots,n\}$,

$$
L(h_{\sigma(1)},\ldots,h_{\sigma(n)})\ne L(h_1,\ldots,h_n).
$$

Both evaluations use the same parameters and the same first-haplotype law.

## Depends on

- [Ordered haplotype likelihood from approximate conditionals](ordered-pac-likelihood.md)
- [The copying conditionals for PAC-A](pac-a-copying-law.md)
- [Permutations of sample positions](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Sources

- N. Li and M. Stephens, [*Modeling Linkage Disequilibrium and Identifying Recombination Hotspots Using Single-Nucleotide Polymorphism Data*](https://stephenslab.uchicago.edu/assets/papers/Li2003.pdf), *Genetics* **165** (2003), 2213–2233, discussion of order dependence in the right column of p. 2216 and Appendix A, equations (A1)–(A3), p. 2231.
