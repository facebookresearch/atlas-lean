# Differences of log-transformed values are log ratios

With positive size factors `s`,
for cells `i`, `i'` and a gene `j`, writing `x = C i j / s i` and `x' = C i' j / s i'` for the
normalized counts of `sizeFactorNormalization C`,
`log (x + 1) - log (x' + 1) = log ((x + 1) / (x' + 1))` (Luecken and Theis 2019,
"Normalization").
