# Single-scale bound, general covering-number form

For a set of empirical `L2` norm
at most `B`, with `B` nonnegative, the complexity is at most `α + B * √(2 * log N / n)`,
where `N` is any natural upper bound on the empirical covering number of the vector set
at scale `α`. Scale zero is allowed; at sample size zero the complexity is zero and the
root-log term vanishes by the division-by-zero convention, but the scale term remains, so
the bound reads zero at most the scale.
