# Nonlinear EnKF accuracy, covariance localization, and coupled climate reanalysis

In high-dimensional chaotic atmosphere–ocean models where ensemble size is orders of magnitude smaller than state dimension, long-time filter accuracy depends on covariance inflation, Schur-product spatial localization, and hybrid variational–ensemble coupling across mismatched ocean and atmosphere timescales.

This frontier node covers the mathematical theory of high-dimensional nonlinear climate data assimilation: catastrophic filter divergence and stability bounds for EnKF with multiplicative variance inflation on dissipative chaotic PDEs, Schur-product Gaspari–Cohn localization mitigating rank deficiency and spurious long-range correlations, hybrid 4D-EnVar optimality, and strongly coupled ocean–atmosphere state and parameter estimation.

## Depends on

- [Equivalence of linear-Gaussian 4D-Var and the Kalman smoother](linear-gaussian-4d-var-kalman-smoother-equivalence.md)
- [Subspace invariance, unbiased covariance update, and large-ensemble limit of the linear EnKF](enkf-unbiased-analysis-and-large-ensemble-limit.md)
- [Ensemble collapse for continuous-time ensemble Kalman inversion](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/eki-ensemble-collapse.md)

## Proof depends on

- [Subspace invariance, unbiased covariance update, and large-ensemble limit of the linear EnKF](enkf-unbiased-analysis-and-large-ensemble-limit.md)

## Expansion

A complete expansion splits this umbrella node into: (1) Kelly–Law–Stuart long-time $L^2$ accuracy theorem for inflated 3D-Var and EnKF on dissipative chaotic systems and catastrophic filter divergence mechanisms (Gottwald and Majda 2013); (2) Schur-product positive-definiteness preservation of compactly supported Gaspari–Cohn (1999) covariance localization; (3) deterministic Ensemble Transform Kalman Filter (ETKF) square-root equivalence removing observation-perturbation sampling error; and (4) cross-domain error-covariance observability conditions for strongly coupled atmosphere–ocean climate reanalysis.

## Sources

- D. T. B. Kelly, K. J. H. Law, and A. M. Stuart, *Well-posedness and accuracy of the ensemble Kalman filter in discrete and continuous time*, Nonlinearity 27(10) (2014), 2579–2603, [DOI:10.1088/0951-7715/27/10/2579](https://doi.org/10.1088/0951-7715/27/10/2579).
- G. A. Gottwald and A. J. Majda, *A mechanism for catastrophic filter divergence in data assimilation for sparse observation networks*, Nonlinear Process. Geophys. 20(5) (2013), 705–712, [DOI:10.5194/npg-20-705-2013](https://doi.org/10.5194/npg-20-705-2013).
- G. Gaspari and S. E. Cohn, *Construction of correlation functions in two and three dimensions*, Q. J. R. Meteorol. Soc. 125(554) (1999), 723–757, [DOI:10.1002/qj.49712555417](https://doi.org/10.1002/qj.49712555417).
- M. Asch, M. Bocquet, and M. Nodet, *Data Assimilation: Methods, Algorithms, and Applications*, SIAM (2016), Chapters 4–6, [DOI:10.1137/1.9781611974546](https://doi.org/10.1137/1.9781611974546).
- K. Law, A. Stuart, and K. Zygalakis, *Data Assimilation: A Mathematical Introduction*, Springer (2015), Section 4.4, [DOI:10.1007/978-3-319-20325-6](https://doi.org/10.1007/978-3-319-20325-6).
