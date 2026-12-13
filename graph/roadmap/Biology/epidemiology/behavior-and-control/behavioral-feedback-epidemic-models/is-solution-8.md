# Solution of the SIR model with Preisach vaccination

The densities `I` and `S` solve
`I' = β I S - δ I` and `S' = -β I S - v(t) S - μ S + μ` at every `t ≥ 0` (derivatives within
`[0, ∞)`, so one-sided at `t = 0`), where `v(t)` is the output of the Preisach operator (`preisach`)
on the input `I` with initial state `ν`; the initial point `(I 0, S 0)` lies in `D` and `ν` is an
initial state compatible with `I 0`. Existence and uniqueness of solutions are not proved here.

## Sources

- J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*, J. Math. Biol. 83 (2021), article 11, eqs. (3), (4) and (13).
