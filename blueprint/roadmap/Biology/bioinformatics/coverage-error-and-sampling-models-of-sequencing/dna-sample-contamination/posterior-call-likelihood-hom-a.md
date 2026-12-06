# Posterior probability that `B` is the minor allele when the target is `AA`

**Posterior probability that `B` is the minor allele when the target is `AA`** (Jun et al.
2012), by Bayes' rule: with the label `B` on the minor allele with prior probability `1/2` and the
target's genotype in Hardy–Weinberg proportions, the posterior probability, under Mathlib's
posterior kernel, that `B` is the minor allele given that the target's genotype `g`, in `A`/`B`
labels, is `AA` is `P(B minor | g = AA) = (1 - f)² / ((1 - f)² + f²)`, where `f = gamete G true`
is the minor allele frequency (the frequency of the allele coded `true` for every `G`).
