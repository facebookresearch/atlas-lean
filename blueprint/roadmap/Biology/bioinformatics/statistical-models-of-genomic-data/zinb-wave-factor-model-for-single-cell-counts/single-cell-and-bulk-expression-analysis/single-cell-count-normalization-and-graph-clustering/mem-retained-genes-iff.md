# The 5% filter

A gene `j` is retained by `sizeFactorNormalization C` exactly when it
carries less than `5%` of the counts of every cell: `C i j < 0.05 * depth i` for every `i`
(Luecken and Theis 2019, "Normalization").
