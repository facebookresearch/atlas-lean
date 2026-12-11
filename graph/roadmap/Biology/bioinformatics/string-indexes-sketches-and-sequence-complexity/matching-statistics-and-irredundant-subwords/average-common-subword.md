# Average common subword score

The score `ACS(s₁, s₂)` of `s₁` against `s₂`, the mean
`(∑_{i < |s₁|} l_{s₁}(i)) / |s₁|` of the matching statistics of `s₁` against `s₂`; it is `0` when
`s₁` is empty, since division by `0` gives `0`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics (the general form `ACS(s₁, s₂) = (∑_{i=1}^{|s₁|} l[i]) / |s₁|`).
