# Tractor Design

The Tractor design matrix, with one row per individual `i`. Its entries are `1` in the intercept
column; in the dosage column of ancestry `0`, or of additional ancestry `j + 2`, the number of the
individual's haplotypes assigned to that ancestry; in the allele-count column of ancestry `r`, the
number of haplotypes assigned to `r` that carry the risk allele; and in covariate column `j`, the
covariate `x i j`. In the source's two-way model these are the columns 1, X1, X2, X3 and the
covariates X4–Xk of logit[Y] = b0 + b1X1 + b2X2 + b3X3 + … + bkXk (Atkinson et al. (2021)).
