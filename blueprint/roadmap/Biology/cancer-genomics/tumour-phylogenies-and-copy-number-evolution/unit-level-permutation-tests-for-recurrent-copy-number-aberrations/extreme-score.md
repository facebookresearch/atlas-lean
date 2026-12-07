# Extreme Score

Maximum oriented score over all consecutive length-`L` windows, including uncalled
windows. For deletions this is the negative of the minimum raw window score.
The theorem assumes `L ≤ M`, giving exactly `M - L + 1` valid starts.
