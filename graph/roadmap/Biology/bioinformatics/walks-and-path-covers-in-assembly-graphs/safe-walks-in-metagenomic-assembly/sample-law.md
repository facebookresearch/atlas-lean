# Law of a metagenomic sample

For letter laws `p : Fin M → PMF A` on a finite alphabet
`A` and a genome length $N$, `sampleLaw N p` is the law of a collection
`X : Fin M → Fin N → A` of $M$ genomes in which every letter $x^m_i$ has law $p^m$ and all the
letters are independent: the product measure $\bigotimes_m \bigotimes_{i < N} p^m$.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Section 2.1 (each genome $X^m$ has IID symbols with law $p^m$, and the genomes are generated independently of each other).
