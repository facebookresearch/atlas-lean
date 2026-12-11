# Add Jump

Adding a stoichiometric jump to a count vector, coordinatewise in `ℤ`. Negative
coordinates are truncated to `0` (`Int.toNat`); under hypothesis `hC` of
`sensitivity_eq_expectation` the truncation never fires at a state with positive
propensity.
