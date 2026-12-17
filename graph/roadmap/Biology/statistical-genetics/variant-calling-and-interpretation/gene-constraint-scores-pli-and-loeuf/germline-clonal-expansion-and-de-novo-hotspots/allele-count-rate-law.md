# Allele Count Rate Law

Law of the Poisson rate `n X`: draw a mutation rate `u` from `g`, then draw
`X` with gamma shape `4 Ne κ u` and rate `4 Ne s`. At `u = 0`, use the
degenerate law at zero. The parameters used below have `Ne, s > 0` and `κ ≥ 1`;
the gamma law is supported on nonnegative reals, so `toNNReal` preserves `n X`.
