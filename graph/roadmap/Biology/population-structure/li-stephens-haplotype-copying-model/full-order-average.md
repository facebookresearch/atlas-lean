# Averaging the PAC likelihood over all orders removes order dependence

Let $L$ be an ordered PAC likelihood for $n\ge 0$ haplotypes from a finite nonempty set $\mathcal H$, at fixed parameter values. For $h\in\mathcal H^n$ and a permutation $\sigma$ of the $n$ sample positions, put $h_\sigma=(h_{\sigma(1)},\ldots,h_{\sigma(n)})$. Let $S_n$ denote the group of these permutations.

The arithmetic average

$$
\overline L(h)=\frac{1}{n!}\sum_{\sigma\in S_n} L(h_\sigma)
$$

is exchangeable: $\overline L(h_\tau)=\overline L(h)$ for every $h$ and every $\tau\in S_n$. Each permutation contributes once even when equal haplotypes make different permutations yield the same tuple. For $n=0$ the only permutation is the identity.

## Depends on

- [Ordered haplotype likelihood from approximate conditionals](ordered-pac-likelihood.md)
- [Permutations of sample positions](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Number of permutations](../../../Combinatorics/permutations/card-perm.md)

## Sources

- N. Li and M. Stephens, [*Modeling Linkage Disequilibrium and Identifying Recombination Hotspots Using Single-Nucleotide Polymorphism Data*](https://stephenslab.uchicago.edu/assets/papers/Li2003.pdf), *Genetics* **165** (2003), 2213–2233, right column of p. 2216, on the average over all orders.
- [Mathlib, `Fintype.expect_equiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Expect.lean#L413-L414), for the finite average with reindexing $\sigma\mapsto\tau\circ\sigma$ on $S_n$.
