# Poisson crossover model of full-sib inheritance

Under `haldaneSibMeasure ι`, the
grandparental origin transmitted by meiosis `j` at position `x ≥ 0` of autosome `k` is the coin
of `(k, j)` changed once at each crossover in `[0, x]`, the crossovers being the arrivals
(`PoissonProcess.count`) of the rate-`1` Poisson process of `(k, j)`. These inheritance
vectors form a `FullSibHaldaneModel` for every family of map lengths `l`: the two-locus laws of
Haldane's model hold, since the number of crossovers between two loci at distance `d` is
Poisson of mean `d` and odd with probability `haldane d`.
