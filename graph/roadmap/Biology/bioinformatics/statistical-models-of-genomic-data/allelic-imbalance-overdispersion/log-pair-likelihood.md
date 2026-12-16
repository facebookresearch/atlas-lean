# Log pair Likelihood

Assume the paired-read likelihood is nonzero. For a candidate alignment its natural log is the
sum of the log base-emission probabilities on both ends plus the log empirical insert
frequency. Without an alignment it equals `(n+m) log(10^(-93/10)/3)` for the pair’s two end
lengths.

## Sources

- Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
