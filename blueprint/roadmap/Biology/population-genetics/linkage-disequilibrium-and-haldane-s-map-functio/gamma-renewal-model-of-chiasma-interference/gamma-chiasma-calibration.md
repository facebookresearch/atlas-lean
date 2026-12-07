# Two-sided stationary gamma chiasma construction, obligate variant and calibration

For every real shape `v ≥ 1`, ordinary gaps have shape `v` and rate `2v`. The independent
product construction uses the length-biased origin-containing gap and a uniform origin within
it, rather than starting an ordinary renewal at the chromosome boundary. It is a probability
measure with independent gaps of the ordinary gamma law, independent uniform chiasma choices
and independent uniform segregations, the segregations independent of the rest. Window counts
are measurable, almost surely finite and integrable; their joint law is invariant under shifts
along the whole line; and the chiasma count is almost surely monotone in map length. The
obligate uniform-anchor variant has almost surely finitely many points and at least one; at
shape one and rate two its one-Morgan mean is three. The pseudo-likelihood `exp (−D)` of the
calibration discrepancy `D` lies in `(0, 1]` and equals one exactly when the simulated mean is
two. Main's `Domains.Biology.PopulationGenetics.GammaRenewalChiasma` proves the Morgan
calibration, the half-thinning to crossovers, the gap moments and the shape-one Haldane limit
for its model `IsGammaChiasmaModel`; they are not restated here.

## Sources

- W. Wong, E. A. Wenger, D. L. Hartl and D. F. Wirth, "Modeling the genetic relatedness of Plasmodium falciparum parasites following meiotic recombination and cotransmission", PLoS Computational Biology 14 (2018), e1005923, https://doi.org/10.1371/journal.pcbi.1005923, Methods, "Simulating meiosis and recombination" and "Model selection: Non-obligate vs obligate chiasma model", where the obligate variant's parameters are calibrated by simulation.
