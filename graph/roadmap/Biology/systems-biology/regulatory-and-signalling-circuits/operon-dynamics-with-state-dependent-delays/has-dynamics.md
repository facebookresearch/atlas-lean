# Has Dynamics

The operon equations with state-dependent delays and growth rate `μ`, as right derivatives
at every `t ≥ 0`:
`M'(t) = βM e^{-μ τM(t)} (vM(E(t)) / vM(E(t - τM(t)))) f(E(t - τM(t))) - (γM + μ) M(t)`,
`I'(t) = βI e^{-μ τI(t)} (vI(M(t)) / vI(M(t - τI(t)))) M(t - τI(t)) - (γI + μ) I(t)` and
`E'(t) = βE I(t) - (γE + μ) E(t)`.
