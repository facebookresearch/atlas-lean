# KFCost

KF's cost class (p. 6): finite nonnegative values, zero exactly on constant admissible
paths in `F`, and, on all admissible paths, monotone under KF's concatenation (Mathlib's
`Path.trans`) and bounded by a constant times total variation. No additivity,
measurability or reparameterization invariance is assumed. Here `cost` is a total
extension of a source cost: it is defined on every path, the three laws constrain it
only on admissible (bounded variation) paths, and two extensions of one source cost can
disagree off that domain.
