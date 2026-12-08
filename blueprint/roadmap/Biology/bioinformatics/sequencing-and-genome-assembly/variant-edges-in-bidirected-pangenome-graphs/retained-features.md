# Retained Features

The pre-normalization filter on a complete table with at least two samples. Keep a feature
if the fraction of values strictly above `minimum` exceeds `prevalence` and its sample standard
deviation (divisor `n - 1`) strictly exceeds `minSD`. The package argument called `min_variance`
is compared to a standard deviation, not a variance.
