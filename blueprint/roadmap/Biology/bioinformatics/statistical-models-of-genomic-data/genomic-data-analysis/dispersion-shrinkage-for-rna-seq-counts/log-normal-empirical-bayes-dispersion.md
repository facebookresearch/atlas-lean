# Log normal empirical bayes dispersion

Log-normal empirical-Bayes dispersion shrinkage for independent RNA-seq counts.
The Gamma law is parameterized by shape and rate, the log-normal prior has positive
variance, sample factors and biological means are positive, and each treatment group
is nonempty. Finitely many genes and a positive number of pseudo-datasets are used.

The statement records the negative-binomial marginal law, biological squared coefficient
of variation, log-normal density, conditional log posterior up to a dispersion-independent
constant, and existence of positive plug-in posterior modes with the equivalent penalty.
The prior location is the empirical median of supplied crude method-of-moments log-dispersions;
the robust variance subtracts the same IQR statistic averaged over pseudo-datasets drawn
from `pseudoExperiment`, which uses common dispersion `exp mHat` and supplied nonnegative
means. `hpseudo` ties the pseudo-dataset random variable to this law; the noise correction
and modes are asserted almost surely. This is an independent-count simulation instance rather
than a prescribed simulation
recipe. Quantile conventions and the crude estimator are supplied inputs.

The qualitative low-count motivation is represented by the exact zero-count instance:
a gene with all counts zero has posterior mode `exp (mHat - vHat)`. No quantitative comparison
between distinct positive-count genes is asserted. The last clauses record the two-group
Wald formula and the empirical-null local FDR definition, without imposing a normal null.

## Sources

- H. Wu, C. Wang and Z. Wu, "A new shrinkage estimator for dispersion improves differential expression detection in RNA-seq data", Biostatistics (2013), Sections 3–4, especially Eq. (4.1), https://doi.org/10.1093/biostatistics/kxs033.
