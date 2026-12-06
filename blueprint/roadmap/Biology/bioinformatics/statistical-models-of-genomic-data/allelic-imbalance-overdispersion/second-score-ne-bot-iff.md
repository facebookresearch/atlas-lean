# Second Score ne bot iff

The second-pass score is finite exactly when the candidate has positive prior and every
observed pair has positive likelihood under it. An unobserved insert size or impossible base
call in a candidate alignment therefore excludes that candidate, regardless of the read weight.

## Sources

- Explicit support convention for the log-score model of Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
