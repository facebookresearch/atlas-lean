# Genotype law of two relatives sharing alleles identical by descent

At a biallelic locus
whose counted allele has frequency `p`, a genotype is the number `g ∈ {0, 1, 2}` of counted
alleles, with the Hardy–Weinberg law `π = hweProb p`. Two relatives share `0`, `1` or `2` alleles
identical by descent with probabilities `k₀`, `k₁`, `k₂`, and the alleles they do not share are
independent draws. Their genotypes `(g, h)` then have the joint law
`k₀ · π(g) · π(h) + k₁ · T(g, h) + k₂ · π(g) · [g = h]`, where `T` is the law given one shared
allele: the genotypes are `a + b` and `a + c` for independent alleles `a`, `b`, `c`, each the
counted allele with probability `p`, so that, with `q = 1 - p`, the rows `g = 0, 1, 2` of `T` are
`(q³, p · q², 0)`, `(p · q², p · q, p² · q)` and `(0, p² · q, p³)`. For `0 ≤ p ≤ 1` and
nonnegative `k₀`, `k₁`, `k₂` with `k₀ + k₁ + k₂ = 1` it is a probability law on pairs with both
marginals `π` (`isPairLaw_ibdPairLaw`). Without inbreeding, `k = (0, 1, 0)` for a parent and child
and `k = (1/4, 1/2, 1/4)` for full siblings.
