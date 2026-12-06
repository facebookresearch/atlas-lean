# Emission eq

At Phred quality `q ≥ 0`, write `ε = phredErrorProb q = 10^(-q/10)`. Marginalizing over the
sequencing-error indicator gives `1 − ε` for a match and `ε/3` for each mismatch.

## Sources

- Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
