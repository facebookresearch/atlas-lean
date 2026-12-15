# Is Controlled SEIR

A state trajectory follows the controlled SEIR dynamics with vaccination
rate `u` and plasma-transfusion rate `p` on `[0, T]`, in integral form:
continuous compartments satisfying `ṡ = -βsi - us`, `ė = βsi - γe`,
`i̇ = γe - μi - pri`, `ṙ = μi + pri + us`. The single-control systems are
`p ≡ 0` (vaccination only) and `u ≡ 0` (plasma only).
