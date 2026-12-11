# Sum emission

For each fixed reference base and nonnegative Phred quality, the four observed-base masses sum
to `1`: one match has mass `1 − ε` and three mismatches have mass `ε/3`, where `ε =
10^(-q/10)`.

## Sources

- Derived from the base-call model of Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
