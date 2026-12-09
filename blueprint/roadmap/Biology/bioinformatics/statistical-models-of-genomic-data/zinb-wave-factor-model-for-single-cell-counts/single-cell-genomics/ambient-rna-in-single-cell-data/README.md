# Ambient RNA in single-cell data

Droplet and microwell single-cell assays capture extracellular "ambient" RNA alongside each cell's own transcripts. Modelling the ambient profile and each cell's contamination fraction turns the detection of a rare transcript class, such as viral RNA, into a per-cell binomial test with a controlled false-positive rate.

- [Binomial test for infected cells under ambient contamination](binomial-test-for-infected-cells-under-ambient-contamination.md)

## The ambient profile

- [Empty barcodes](empty-barcodes.md)
- [Ambient count of a gene](ambient-count.md)
- [Ambient profile](ambient-profile.md)
- [Viral share of the ambient RNA](viral-share.md)
- [Ambient Profile eq div](ambient-profile-eq-div.md)
- [Ambient Profile nonneg](ambient-profile-nonneg.md)
- [Sum ambient Profile](sum-ambient-profile.md)
- [Sum ambient Profile le one](sum-ambient-profile-le-one.md)
- [Ambient Profile le one](ambient-profile-le-one.md)
- [When an ambient proportion lies strictly between `0` and `1`](ambient-profile-pos-and-lt-one-iff.md)
- [Viral Share nonneg](viral-share-nonneg.md)
- [Viral Share le one](viral-share-le-one.md)

## The ambient fraction of a cell

- [Programs with the ambient profile appended](augmented-programs.md)
- [Usage fit of a cell](is-usage-fit.md)
- [Ambient fraction of a cell](ambient-fraction.md)
- [Augmented Programs none](augmented-programs-none.md)
- [Sum augmented Programs some](sum-augmented-programs-some.md)
- [A usage fit exists](exists-is-usage-fit.md)
- [Ambient Fraction nonneg](ambient-fraction-nonneg.md)
- [Ambient Fraction le one](ambient-fraction-le-one.md)

## The per-cell test

- [Infection threshold](infection-threshold.md)
- [Binom Tail infection Threshold succ le](binom-tail-infection-threshold-succ-le.md)
- [Lt binom Tail of lt infection Threshold](lt-binom-tail-of-lt-infection-threshold.md)
- [The threshold is the inverse survival function](is-least-infection-threshold.md)
- [Infection Threshold le](infection-threshold-le.md)
- [More transcripts, higher threshold](infection-threshold-mono-trials.md)
- [Higher null probability, higher threshold](infection-threshold-mono-prob.md)
- [A higher level, a lower threshold](infection-threshold-anti-level.md)
- [The false-positive bound](measure-real-infection-threshold-lt-le.md)

## Calls for a cell

- [Infected-cell call](is-infected-call.md)
- [Calls control the false-positive rate of every cell](measure-real-is-infected-call-le.md)
- [Deeper or more contaminated cells need more viral transcripts](infection-threshold-le-of-le.md)

## Sensitivity

- [Ambient transcripts of a cell](ambient-reads.md)
- [Ambient Reads le](ambient-reads-le.md)
- [Sensitivity of the call](sensitivity.md)
- [The sensitivity is the probability of a call](measure-real-lt-add-eq-sensitivity.md)
- [The sensitivity is the probability that the infected cell is called](measure-real-is-infected-call-add-eq-sen.md)
- [The sensitivity as an explicit convolution](sensitivity-eq-sum.md)
- [Sensitivity nonneg](sensitivity-nonneg.md)
- [Sensitivity le one](sensitivity-le-one.md)
- [The sensitivity rises with the level](sensitivity-mono-level.md)
- [Average sensitivity over sampled cells](mean-sensitivity.md)
- [The receiver operating characteristic rises with the level](mean-sensitivity-mono-level.md)
