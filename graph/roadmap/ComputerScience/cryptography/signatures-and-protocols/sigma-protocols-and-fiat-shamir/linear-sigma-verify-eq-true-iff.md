# Verifier in the linear Sigma protocol

For `q` prime, finite witness space `V`, and
 target space `W` with decidable equality, both over `ZMod q`, the verifier of
`linearSigma ψ target` accepts `(t, c, z)` for statement `y` exactly when
`ψ y z = t + c • target y`.
