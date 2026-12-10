# Every PSD second moment has an encoding model

A representational model can be given as a second-moment matrix of activity profiles or as an encoding model with features and a weight prior. This page asks whether every candidate second-moment matrix can be written as an encoding model with uncorrelated, equal-variance feature weights.

Let $K$ be the number of experimental conditions and $P$ the number of measurement channels. An encoding model writes the $K \times P$ activity matrix as $U = M W$, with a feature matrix $M \in \mathbb{R}^{K \times Q}$ (the value of each of $Q$ features in each condition) and feature weights $W \in \mathbb{R}^{Q \times P}$ whose columns have a zero-mean prior with covariance $\Omega$. The model predicts the second-moment matrix $G = M \Omega M^{\mathsf T}$ of the activity profiles. Identity weight covariance means $\Omega = I$. Let $G$ be a $K \times K$ positive semidefinite matrix, with orthonormal eigenvectors $v_q$ and corresponding eigenvalues $\lambda_q \ge 0$, $q = 1, \dots, K$, so that $G = \sum_q \lambda_q v_q v_q^{\mathsf T}$.

**Proposition.** Every positive semidefinite $G$ arises from an encoding model with identity weight covariance: take the columns of $M$ to be the eigenvectors $v_q$ of $G$ scaled by $\sqrt{\lambda_q}$, so that $G = M M^{\mathsf T}$.

## Sources

- J. Diedrichsen, N. Kriegeskorte, "Representational models: a common framework for understanding encoding, pattern-component, and representational-similarity analysis", PLoS Computational Biology 13(4) (2017) e1005508, Results, encoding models with a prior, Eq. (15), <https://doi.org/10.1371/journal.pcbi.1005508> (PMC5421820).
