# Has Nodal Controllable Realization

The network of arbitrary-order rational nodal systems admits a controllable
parameter realization with node-level input matrix `B`. The free parameters are the
denominator coefficients `den` (monic normalization, so `ddeg i` free coefficients),
the numerator coefficients `num` (`ndeg i + 1` free coefficients), and the coupling
weights `Atilde` preserving the structural zeros of `A`; all polynomial coefficients
are nonzero. `W` right-inverts `1 - Atilde * diag γ` to resolve the feedthrough loop.
Each nodal realization is minimal (controllable and observable Kalman tests), and the
network Kalman matrix has full rank `totalStates ddeg`.
