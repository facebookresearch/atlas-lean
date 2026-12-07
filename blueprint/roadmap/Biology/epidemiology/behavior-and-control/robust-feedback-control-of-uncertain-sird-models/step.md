# One day of the uncertain SIRD model

For the rates `δ v d : ℝ` of a day, a control
`u : ℝ` and a state `x = (S, I, R, D)`, `step δ v d u x` is the state of the next day,

`(S - δ I, (1 + δ) I - v u - d I, R + v u, D + d I)`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Section 2.1, Eq. (1). https://doi.org/10.48550/arXiv.2011.00790
