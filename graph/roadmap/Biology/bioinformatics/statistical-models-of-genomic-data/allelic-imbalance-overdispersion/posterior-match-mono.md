# Posterior match mono

Fix nonnegative candidate weights and one observed base `b`. If candidate `w` has reference
base `b`, raising the call quality from `q` to `q′ ≥ q` cannot lower its normalized updated
weight. At each quality the update multiplies every candidate weight by its own base emission
and normalizes by their sum, assigning zero at zero evidence. Other candidates may match too.

## Sources

- Monotonicity consequence of the emission model of Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
