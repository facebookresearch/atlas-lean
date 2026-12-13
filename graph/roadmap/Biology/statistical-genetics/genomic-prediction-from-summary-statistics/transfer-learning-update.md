# Transfer Learning Update

TL-PRS starts from source-population effects and follows the squared-residual
coordinate gradient, with covariate effects fixed. Each iteration updates all markers
simultaneously. LD-block updates retain only within-block Gram entries and agree with
the full update when the cross-block entries vanish, including the one-block case.
A positive learning rate and a finite stopping count are selected by maximizing
validation prediction accuracy over a finite nonempty candidate set. The supplied
`validationAccuracy Cval Yval predictions` represents the source's predicted R²;
its covariate-adjustment and evaluation procedure are left abstract. It is distinct
from the squared training loss and from the population-moment quantity
`PRSModel.accuracySq`. The delivered effects `selectedFit` are the iterate at the
selected pair, and the delivered score is their dot product with the genotypes.
Ties are unspecified. Early stopping does not assert a global training-loss minimum.

In summary-statistics mode, `targetCross` estimates $G^{\top}Y$ from target-population GWAS,
`R` is a reference panel of the target ancestry, and `covariateCross` supplies the
covariate adjustment in cross-product form. These inputs must use matching scales and
genotype coding. Their exact-statistics specialization recovers the block update;
no statistical accuracy guarantee for the estimates is asserted. Two ordinary source
effect vectors may be mixed with a weight in $[0, 1]$, either to form a score directly
or to initialize the same iteration. Sample sizes and marker counts are positive;
the finite nonempty validation candidate set makes parameter selection explicit.

## Sources

- Z. Zhao et al., "The construction of cross-population polygenic risk scores using transfer learning", American Journal of Human Genetics 109 (2022), DOI 10.1016/j.ajhg.2022.09.010 (PMC9674947), Material and methods: "Polygenic risk score construction using single-ancestry GWAS summary statistics" (the score), "Transfer learning (TL-PRS) using single-ancestry GWAS summary statistics" (the model, the squared loss, Equation 1 with initial value `βpre`, LD blocks, early stopping, the learning rate and number of iterations chosen by validation prediction accuracy over a small grid, and $G^{\top}Y$ from target summary statistics with $G^{\top}G$ from a target-ancestry reference panel), "Combining multiple GWAS summary statistics from different ancestries" (the mixture with weight in $[0, 1]$, also as initial value) and "Analysis of SAS and AFR samples in the UK Biobank" (R² adjusted for age, sex and the top four principal components). The agreement of the LD-block update with the full update when the cross-block entries vanish, and the exact-statistics recovery of the block update, are derived here; the source does not state them.
