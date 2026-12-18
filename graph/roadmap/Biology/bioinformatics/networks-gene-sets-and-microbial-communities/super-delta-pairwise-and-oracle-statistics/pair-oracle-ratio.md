# Pair Oracle Ratio

With target vectors `x, y` and reference vectors `r, s` of the same respective lengths,
return `T(x − r, y − s) / T(x, y)`, where `T` is the pooled two-sample statistic for zero
contrast. For any real data this is defined; if the oracle statistic `T(x,y)` is zero the
ratio is zero by convention, not evidence for a statistical approximation.
