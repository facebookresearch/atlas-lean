# Copy-number gain timing for singular and mixed-length histories

For a square history
matrix `G : HistoryMatrix (Fin (K + 1)) K` with `G.toMatrix.det = 0`, the allele-state
distribution `G.stateFreq` is not injective on the time simplex `timeSimplex K`. For a finite
family of history matrices `H h : HistoryMatrix ι (K h)`, where history `h` has `K h` gains,
and an allele-state distribution `q` with some nonempty feasible set `(H h).feasible q`, every
choice of a stage `endpoint h` for each history has an attained maximum over the family: some
history `h` and timing `t` feasible for it give the greatest value of `u (endpoint h')` over all
histories `h'` and timings `u` feasible for `H h'`.

The cases of an invertible square history matrix, of one history, and of a family with the same
number of gains are proved in `Domains.Biology.CancerGenomics.CopyNumberGainTiming`
(`timing_unique`, `isGreatest_stageBound`, `exists_eq_familyStageBound`).

Source: Z. Wang et al., "Evolving copy number gains promote tumor expansion and bolster
mutational diversification", Nature Communications 15 (2024) 2025, Methods, "Estimating the
upper bounds of SCNA timing", Eqs. (8)–(9) and the linear program after them,
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). The source does not prove the
attainment of the maxima or the non-injectivity for a general singular square history matrix.
