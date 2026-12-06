# Residual over-dispersion in single-cell expression

In single-cell RNA-seq, a gene's biological over-dispersion is strongly confounded with its mean expression, so raw differences in variability between cell populations largely mirror differences in mean. Regressing log over-dispersion on log mean inside a hierarchical Poisson–gamma model yields a residual over-dispersion parameter that measures cell-to-cell heterogeneity free of this confounding; a geometric-mean constraint and its degenerate Gaussian prior make the spike-in-free version identifiable.

- [Residual over-dispersion regression and the differential variability test](residual-over-dispersion-regression-and-the-differential-variability-test.md)
- [Degenerate Gaussian prior under a geometric-mean identifiability constraint](degenerate-gaussian-prior-under-a-geometric-mean-identifiability-constraint.md)

## The Poisson–gamma hierarchy

- [Technical noise law of a cell](technical-noise-law.md)
- [The technical noise law is a probability law](is-probability-measure-technical-noise-l.md)
- [Mean of the technical effect](integral-id-technical-noise-law.md)
- [Variance of the technical effect](variance-technical-noise-law.md)
- [Biological noise law of a gene](biological-noise-law.md)
- [The biological noise law is a probability law](is-probability-measure-biological-noise.md)
- [Mean of the biological effect](integral-id-biological-noise-law.md)
- [Over-dispersion is the variance of the biological effect](variance-biological-noise-law.md)
- [Integrating out the biological effect gives a negative binomial likelihood](integral-biological-noise-law-poisson-ex.md)
- [The conditional count law is the integrated Poisson law](count-kernel-real-singleton-eq-integral.md)
- [The BASiCS negative binomial likelihood](count-kernel-real-singleton-eq-gamma.md)
- [Over-dispersion is the excess variance beyond Poisson noise](mean-variance-count-kernel.md)

## The mean–dispersion trend and residual over-dispersion

- [Gaussian radial basis function](grbf.md)
- [Radial basis functions are positive](grbf-pos.md)
- [Radial basis functions are at most one](grbf-le-one.md)
- [A radial basis function peaks exactly at its centre](grbf-eq-one-iff.md)
- [Mean–dispersion trend](trend.md)
- [The trend is measurable](measurable-trend.md)
- [Without basis functions the trend is linear in the log mean](trend-zero-basis.md)
- [Residual over-dispersion](residual-overdispersion.md)
- [Log over-dispersion is trend plus residual](log-eq-add-residual-overdispersion.md)
- [Over-dispersion from trend and residual](exp-add-residual-overdispersion.md)
- [The residual recovers its value](residual-overdispersion-exp-add.md)
- [Positive residual means more variability than the trend](residual-overdispersion-pos-iff.md)
- [Negative residual means less variability than the trend](residual-overdispersion-neg-iff.md)

## The regression prior

- [Prior law of residual over-dispersion](residual-prior.md)
- [The residual prior is a probability law](is-probability-measure-residual-prior.md)
- [Joint regression prior of mean and over-dispersion](joint-prior.md)
- [The joint prior is a probability law](is-probability-measure-joint-prior.md)
- [Residual over-dispersion removes the mean–variance confounding](map-residual-overdispersion-joint-prior.md)
- [Residual over-dispersion is a priori independent of mean expression](indep-fun-residual-overdispersion-joint.md)
- [Conditional prior of over-dispersion given the mean](log-tkernel.md)
- [The log-`t` kernel at a mean](log-tkernel-apply.md)
- [Regression prior as a hierarchical prior](joint-prior-eq-comp-prod.md)
- [Means and over-dispersions are positive under the joint prior](ae-pos-joint-prior.md)
- [Student's law as a scale mixture of Gaussians](bind-gaussian-real-gamma-measure-eq-resi.md)
- [Conjugate update of the mixing precision](gaussian-pdfreal-mul-gamma-pdfreal.md)

## Hyperpriors of the trend

- [Prior of the trend variance](variance-hyperprior.md)
- [The variance prior is a probability law](is-probability-measure-variance-hyperpri.md)
- [The trend variance is positive](ae-pos-variance-hyperprior.md)
- [Prior of the trend coefficients given the variance](coefficient-kernel.md)
- [Conditional moments of the trend coefficients](integral-covariance-coefficient-kernel.md)
- [Hyperprior of the trend](trend-hyperprior.md)
- [The trend hyperprior is a probability law with an inverse-gamma variance](is-probability-measure-trend-hyperprior.md)

## Decomposition of the over-dispersion change

- [Mean and residual contributions to an over-dispersion change](logb-div-eq-mean-add-residual.md)
- [At equal mean contributions the residual change is the over-dispersion change](logb-div-eq-residual-change.md)

## Posterior summaries of the residual change

- [Two-sided tail probability of the residual change](tail-prob.md)
- [One-sided probability of an increase](up-prob.md)
- [Sign statistic of the residual change](sign-statistic.md)
- [At tolerance zero the tail probability misses only ties](tail-prob-zero.md)
- [At tolerance zero the tail probability is identically one](tail-prob-zero-eq-one.md)
- [The zero-tolerance tail rule calls every gene](lt-tail-prob-zero.md)
- [Absolutely continuous laws have no ties](measure-ties-eq-zero.md)
- [Tail probabilities decrease with the tolerance](tail-prob-antitone.md)
- [The tail probability splits by sign](tail-prob-eq-add.md)
- [Tail probabilities lie in the unit interval](tail-prob-mem-icc.md)
- [The sign statistic is a distance from one half](sign-statistic-eq-abs.md)
- [The sign statistic lies in the unit interval](sign-statistic-mem-icc.md)
- [Without ties the sign statistic compares the one-sided probabilities](sign-statistic-eq-abs-sub.md)
- [The zero-tolerance rule in terms of `π`](lt-sign-statistic-iff.md)
