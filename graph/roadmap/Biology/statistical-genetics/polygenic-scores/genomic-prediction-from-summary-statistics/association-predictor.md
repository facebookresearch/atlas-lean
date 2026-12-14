# Association Predictor

SumHer's baseline-one expected-statistic predictor of SNP `j`:
`1 + n * ∑ l ∈ W j, (LDScore.ldCorr C j l) ^ 2 * perSnpHeritability a τ l`, using the
reference-panel correlations `LDScore.ldCorr C j l` and a prescribed neighborhood `W j` of
each SNP.
