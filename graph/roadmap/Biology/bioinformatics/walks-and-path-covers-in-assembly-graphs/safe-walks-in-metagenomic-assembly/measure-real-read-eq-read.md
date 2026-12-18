# Probability that two reads agree

Let `p : Fin M → PMF A` be letter laws and let
`(k₁, i₁)` and `(k₂, i₂)` be two occurrences of length $\ell$ in genomes of length $N$, in
different genomes ($k_1 \ne k_2$) or at disjoint windows of one genome ($i_1 + \ell \le i_2$ or
$i_2 + \ell \le i_1$). Under `sampleLaw N p` the reads `factorAt (X k₁) ℓ i₁ _` and
`factorAt (X k₂) ℓ i₂ _` (the length-$\ell$ factors `MetaMathlibExt.Words.factorAt` of the two
genomes at the two starts) are equal with probability $(\sum_a p^{k_1}(a) p^{k_2}(a))^\ell$.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Section 3, equation (3.1).
