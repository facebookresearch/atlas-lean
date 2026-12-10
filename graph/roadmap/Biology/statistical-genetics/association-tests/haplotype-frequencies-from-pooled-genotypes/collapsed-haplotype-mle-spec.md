# Collapsed-data haplotype reconstruction

A haplotype on `L` loci is a vector
`y : Fin L → Bool` (`true` marks the variant allele), and `f` is the population law of a
haplotype. A pool of `k` diploid individuals holds `K = 2 * k` independent haplotypes of law
`f`; its collapsed vector is `true` exactly at the loci where at least one of them is `true`.
For a set `Λ` of loci, let `f₀(Λ)` and `g₀(Λ)` be the probabilities that a haplotype, and the
collapsed vector of a pool, are `false` at every locus of `Λ`. Then `g₀(Λ) = f₀(Λ) ^ K` for
every `Λ`.

Let `z₁, …, zₙ`, with `n > 0`, be collapsed vectors, and let `n₀(Λ)` be the number of them
that are `false` at every locus of `Λ`. For every `Λ`, `n₀(Λ) / n` is the sample proportion
of the indicators that `zᵢ` is `false` on `Λ`, and it maximizes their Bernoulli likelihood
over `[0, 1]`. Some law `ĝ` on collapsed vectors maximizes `∏ᵢ g(zᵢ)` over all laws `g` and
is `false` on every `Λ` with probability `n₀(Λ) / n`. Some real-valued function `f̂` on
haplotypes has, for every `Λ`, sum over the haplotypes `false` on `Λ` equal to the `K`-th
root of that probability of `ĝ`, and for every haplotype `y`, with `Λ(y)` and `Λ'(y)` the
loci where `y` is `false` and `true`,
`f̂(y) = (n₀(Λ(y)) / n) ^ (1 / K) +
∑_{r = 1}^{|Λ'(y)|} (-1) ^ r ∑_{S ⊆ Λ'(y), |S| = r} (n₀(Λ(y) ∪ S) / n) ^ (1 / K)`.
The positivity of `n` and `k` supplies the source's nonempty sample and pool.

## Sources

- A. Y. Kuk, X. Li, J. Xu and J. Xu, "An EM algorithm based on an internal list for estimating haplotype distributions of rare variants from pooled genotype data", *BMC Genetics* 14:82 (2013), Methods, Eq. 1, https://doi.org/10.1186/1471-2156-14-82, PMCID: PMC3847674.
