# Climate data assimilation

Strong-constraint four-dimensional variational (4D-Var) data assimilation, exact adjoint gradients, linear-Gaussian equivalence to the Kalman smoother, and sequential ensemble Kalman filtering for climate state estimation.

- [Strong-constraint four-dimensional variational (4D-Var) objective](strong-constraint-4d-var-objective.md)
- [Adjoint gradient formula for strong-constraint 4D-Var](adjoint-gradient-for-4d-var.md)
- [Equivalence of linear-Gaussian 4D-Var and the Kalman smoother](linear-gaussian-4d-var-kalman-smoother-equivalence.md)
- [Perturbed-observation ensemble Kalman filter (EnKF) cycle](ensemble-kalman-filter-climate-assimilation.md)
- [Subspace invariance, unbiased covariance update, and large-ensemble limit of the linear EnKF](enkf-unbiased-analysis-and-large-ensemble-limit.md)
- [Nonlinear EnKF accuracy, covariance localization, and coupled climate reanalysis](coupled-nonlinear-climate-assimilation-frontier.md)
- [Strong-constraint 4D-Var with one observation time is 3D-Var](strong-constraint-four-dvar-cost-zero-eq.md)
- [Weak-constraint four-dimensional variational (4D-Var) cost functional](weak-constraint-four-dvar-cost.md)
- [Flow separation from a trajectory on the attractor](attractor-relative-flow-separation.md)
- [Long-time mean-square bound for the additively inflated EnKF](additively-inflated-enkf-mean-square-bound.md)
- [Kalman gain with Schur-localized forecast covariance](schur-product-covariance-localization.md)

## Related topics

- [Variational data assimilation (3D-Var)](../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/README.md): static quadratic cost, normal equations, and Woodbury identity.
- [Data assimilation](../../../Probability/statistical-estimation/data-assimilation/README.md): 3D-Var unique minimizer and bootstrap particle-filter convergence.
- [Finite-horizon adjoint via augmented-state backpropagation](../../../ComputerScience/machine-learning/neural-networks/finite-horizon-adjoint-via-augmented-state-backp/README.md): discrete-time backward adjoint recursion.
- [Kalman filter](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/README.md): exact linear-Gaussian sequential filtering and full-history posterior.
- [Ensemble Kalman inversion](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/README.md): empirical-covariance ensemble update and invariant subspace theorem.
- [Ensemble Kalman filtering of epidemic models](../../../Biology/epidemiology/epidemic-inference-and-testing/inference-from-surveillance-data/ensemble-kalman-filtering-of-epidemic-models/README.md): dual state-and-parameter EnKF formulation.
- [Bayesian inverse problems](../../../Probability/bayesian-statistics/bayesian-inverse-problems/README.md): posterior measure formulation and Hellinger well-posedness.
