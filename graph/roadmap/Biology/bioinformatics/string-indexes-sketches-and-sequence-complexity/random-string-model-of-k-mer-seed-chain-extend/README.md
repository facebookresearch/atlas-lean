# Random-string model of k-mer seed-chain-extend

## Chains

- [k-mer anchor between two strings](is-anchor.md)
- [Chain of k-mer anchors](is-chain.md)
- [Coordinate span of a chain](span.md)
- [Linear-gap chain score](score.md)
- [Optimal chain of anchors](is-optimal-chain.md)
- [Alignment-matrix cells of an anchor](anchor-cells.md)
- [Extension rectangle between two anchors](gap-cells.md)
- [Cells a chain can align](align-cells.md)
- [Number of recoverable homologous bases](recoverable-count.md)
- [Recoverability of a chain](recoverability.md)
- [Extension cost of a chain](extension-cost.md)
- [Number of k-mer anchors](num-anchors.md)
- [Number of homologous anchors](num-homologous.md)
- [Number of spurious anchors](num-spurious.md)
- [Chaining cost model](chaining-cost.md)

## Model

- [Point-substitution probability](mutation-prob.md)
- [Pairs of strings of the seed-chain-extend model](sample.md)
- [Probability of a pair of strings](sample-prob.md)
- [Random-string point-substitution law](law.md)

## Chain Lemmas

- [Optimal chains exist](exists-is-optimal-chain.md)
- [Recoverability is nonnegative](recoverability-nonneg.md)
- [Recoverability is at most one](recoverability-le-one.md)

## Model Lemmas

- [Point substitution is symmetric](mutation-prob-comm.md)
- [Point-substitution probabilities are nonnegative](mutation-prob-nonneg.md)
- [Point-substitution probabilities sum to one](sum-mutation-prob.md)

## Law Lemmas

- [Pair probabilities are nonnegative](sample-prob-nonneg.md)
- [Pair probabilities sum to one](sum-sample-prob.md)
- [The random-string law is a probability measure](is-probability-measure-law.md)
- [Expectations under the random-string law](integral-law.md)
- [Probabilities under the random-string law](law-real-eq-sum.md)

## Anchor Probability

- [Anchors of random strings, letter by letter](is-anchor-of-fn-iff.md)
- [Probability of a homologous anchor](law-real-is-anchor-homologous.md)
- [Probability of a spurious anchor](law-real-is-anchor-of-ne.md)

## Expectations

- [Expected number of homologous anchors](integral-num-homologous.md)
- [Expected number of spurious anchors](integral-num-spurious.md)
- [Anchors split into homologous and spurious ones](num-anchors-eq-add.md)
- [Expected number of anchors](integral-num-anchors.md)

## Parameters

- [Mutation exponent](mutation-exponent.md)
- [Seed length of the main theorem](seed-length.md)
- [Homologous gap bound](gap-bound.md)
- [Gap parameter of the main theorem](gap-parameter.md)
- [Homologous k-mer survival at k = C log₄ n](one-sub-rpow-eq.md)
- [Number of DNA k-mers at k = C log₄ n](four-rpow-eq.md)
- [Divergence below 0.206 bounds the mutation exponent](mutation-exponent-lt.md)
- [Existence of compatible seed constants](exists-seed-constant-iff.md)
