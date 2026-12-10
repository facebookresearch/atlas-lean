# Full Column

The columns of the Tractor design: the intercept, the local-ancestry dosage columns of ancestry
`0` and of each additional ancestry `j + 2` (ancestry `1` is the dosage reference and has no
column), one ancestry-specific allele-count column for each ancestry, and the covariates. Of the
dosage columns, `none` is that of ancestry `0` and `some j` that of ancestry `j + 2`. Atkinson et
al. (2021) state the two-way model logit[Y] = b0 + b1X1 + b2X2 + b3X3 + … + bkXk, with "X4–Xk ...
other covariates, such as age, sex, the estimate of global ancestry", and remark that the model "is
designed for a two-way admixed scenario but can be readily scaled to an arbitrary number of
ancestries with the addition of terms".
