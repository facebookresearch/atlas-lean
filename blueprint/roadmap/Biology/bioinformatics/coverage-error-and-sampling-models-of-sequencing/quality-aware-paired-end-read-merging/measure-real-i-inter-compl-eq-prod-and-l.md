# Probability that independent base calls are all correct

**Probability that independent base calls are all correct** (Zhang et al. 2014, Section 2.1,
which takes the errors of base calls to be independent events). For finitely many base calls `i`
with scores `Qᵢ ≥ 0`, whose error events `Wᵢ`, measurable sets of a measure space, are independent
with probabilities `e(Qᵢ) = 10 ^ (-Qᵢ / 10)` (`ReadMixtureContamination.phredErrorProb`), the
probability that all calls are correct is `∏ᵢ (1 - e(Qᵢ))`, and if every `Qᵢ > 0`, its logarithm
is `∑ᵢ log (1 - 10 ^ (-Qᵢ / 10))`. A call of score `0` is wrong with probability `1`, so with such
a call the probability is `0`, whose logarithm is `-∞`.

The scores are real, as `phredErrorProb` takes them; for integer Phred scores, `Qᵢ > 0` means
`Qᵢ ≥ 1`. Independence of the events makes the measure a probability measure. Here `log` is
`Real.log`, `10 ^ x` is `Real.rpow`, and probabilities are `Measure.real`.
