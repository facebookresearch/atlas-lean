# Minimal Clade Size

The **minimal clade size** of the individual `i` in the coalescent of a sample of `n` genes
driven by the steps `ω`. For every `ω`, it is the size of the block of `i` in the first of the
states `Y 0, …, Y (n - 1)` of the jump chain started from the partition into singletons `⊥`
(`ProbabilityTheory.ctmcJumpChain`, `ProbabilityTheory.ctmcJumpPrefix`) in which `i` is not
alone, and `1` if there is none. The coalescent is the path process
(`ProbabilityTheory.ctmcPath`) started from `⊥`, whose states are those of its jump chain; under
the law `LambdaPartitionCoalescent.inputMeasure Λ n` of the steps it is the Λ-coalescent. When
the jump chain moves by mergers, each merging at least two blocks, and stays put once no merger
can happen, every merger happens within the first `n - 1` jumps, and the value is the size of the
block of `i` right after the first merger in which `i` takes part, and `1` if `i` takes part in
none.
