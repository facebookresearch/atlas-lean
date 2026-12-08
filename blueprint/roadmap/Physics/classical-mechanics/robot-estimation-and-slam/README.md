# Robot estimation and SLAM

State estimation, Lie-group filtering, pose-graph SLAM, semidefinite synchronization, and visual-inertial observability: Kalman LMMSE optimality, Joseph-form updates, Kalman–LQR duality, EKF, UKF, and invariant EKF, factor-graph MAP and Schur marginalization, SE-Sync relaxation and certification, and nonlinear VIO observability.

## Linear, nonlinear, and Lie-group filtering

- [Affine History Space](affine-history-space.md)
- [Kalman filter linear MMSE optimality without Gaussianity](kalman-filter-linear-mmse-optimality.md)
- [Joseph-form covariance update and positive-semidefinite preservation](joseph-form-covariance-update-and-psd-preservation.md)
- [Kalman–LQR duality and steady-state Riccati convergence](kalman-lqr-duality-and-steady-state-riccati-convergence.md)
- [Extended Kalman filter recursion for nonlinear state-space models](extended-kalman-filter-recursion-on-nonlinear-systems.md)
- [Local exponential stability of the discrete-time extended Kalman filter](local-exponential-stability-of-the-extended-kalman-filter.md)
- [Unscented transform and second-order moment accuracy](unscented-transform-and-second-order-moment-accuracy.md)
- [Group-affine dynamical systems on matrix Lie groups](group-affine-systems-on-matrix-lie-groups.md)
- [Invariant extended Kalman filter and exact log-linear error dynamics](invariant-ekf-exact-log-linear-error-dynamics.md)

## Pose-graph SLAM and SE-Sync semidefinite relaxation

- [Factor-graph MAP estimation and on-manifold pose-graph nonlinear least squares](factor-graph-map-estimation-and-pose-graph-nls.md)
- [Pose-graph gauge freedom and anchor observability](pose-graph-gauge-freedom-and-anchor-observability.md)
- [Schur complement marginalization and information-matrix sparsity](schur-complement-marginalization-and-information-sparsity.md)
- [Pose-graph synchronization QCQP under Langevin and Gaussian noise](chordal-and-langevin-pose-graph-synchronization-qcqp.md)
- [Translational Schur elimination in SE-Sync](translational-schur-elimination-in-se-sync.md)
- [SE-Sync Shor semidefinite relaxation and global optimality certificate](se-sync-shor-semidefinite-relaxation-and-dual-certificate.md)
- [Exact recovery noise threshold for SE-Sync](exact-recovery-noise-threshold-for-se-sync.md)

## Nonlinear and visual-inertial observability

- [Hermann–Krener nonlinear observability rank condition](hermann-krener-nonlinear-observability-rank-condition.md)
- [Four-DOF unobservable subspace of monocular visual-inertial odometry](unobservable-subspace-of-monocular-visual-inertial-odometry.md)
- [Observability inconsistency of standard EKF visual-inertial odometry](observability-inconsistency-of-standard-ekf-vio.md)

## Related topics

- [Kalman filter](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/README.md): exact Gaussian filtering posterior and step validity.
- [Hidden Markov and Kalman laws](../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/README.md): equivalence of sequential Kalman updates and batch conditioning.
- [Multiple view geometry](../../../Geometry/affine-and-projective-geometry/multiple-view-geometry/README.md): fundamental and essential matrices and relative camera poses.
- [Observability of linear systems](../../../Analysis/control-theory/observability-of-linear-systems/README.md): Gramians, rank tests, and observer separation.
