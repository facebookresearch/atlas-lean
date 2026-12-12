# Ancestry Mixed Model

Centered Gaussian working model for the plug-in procedure. The matrix contains local
ancestry dosages standardized using empirical ancestry means and variances; `GREML.grm`
builds its kinship matrix and `GREMLREML.gremlCov` supplies the variance-component covariance.
Global ancestry and principal components enter as fixed effects before this centered model.
