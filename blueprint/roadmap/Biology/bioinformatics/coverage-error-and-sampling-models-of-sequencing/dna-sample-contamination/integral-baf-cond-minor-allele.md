# Conditional mean of the modelled BAF at `AA` markers with the minor-allele covariate

**Conditional mean of the modelled BAF at `AA` markers with the minor-allele covariate** (Jun
et al. 2012): if the label `B` sits on the minor allele with probability `1/2` independently of the
genotypes, the target's genotype follows Hardy–Weinberg proportions and the contaminant's two
alleles are drawn independently from the population allele frequencies (`minorAlleleLaw`), then at
a marker where the target's genotype `g`, in `A`/`B` labels, is `AA`

`E[BAF | g = AA] = α f (1 - f) / ((1 - f)² + f²)`

for the modelled BAF `baf`, where `f = gamete G true` is the minor allele frequency. The identity
holds for every `f ∈ [0, 1]`: `f ≤ 1/2`, which makes the allele coded `true` the minor one, is not
needed.
