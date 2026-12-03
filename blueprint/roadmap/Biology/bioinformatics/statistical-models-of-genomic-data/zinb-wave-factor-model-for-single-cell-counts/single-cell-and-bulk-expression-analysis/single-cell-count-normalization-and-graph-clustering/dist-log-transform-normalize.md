# Distances in the transformed space measure fold changes

With positive size factors
`s`, for cells `i`, `i'` and a gene `j`, writing `x = C i j / s i` and `x' = C i' j / s i'` for
the normalized counts of `sizeFactorNormalization C`, the distance between `log (x + 1)` and
`log (x' + 1)` is `|log ((x + 1) / (x' + 1))|`, the absolute log fold change of the offset
values (Luecken and Theis 2019, "Normalization").
