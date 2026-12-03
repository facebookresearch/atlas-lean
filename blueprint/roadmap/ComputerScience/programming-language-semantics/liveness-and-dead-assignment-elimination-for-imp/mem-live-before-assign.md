# Liveness before assignment

An identifier is live before `x := a` exactly when it occurs in
`a` or is live out and differs from `x`.
