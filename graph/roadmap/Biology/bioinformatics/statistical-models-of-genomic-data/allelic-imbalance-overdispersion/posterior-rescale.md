# Posterior rescale

Multiplying every prior weight by the same `c > 0` and every single-sample likelihood by the
same `d > 0` leaves the entire normalized posterior unchanged. This holds also at zero joint
evidence, where both normalized functions vanish.

## Sources

- Normalization identity for the first-pass model of Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
