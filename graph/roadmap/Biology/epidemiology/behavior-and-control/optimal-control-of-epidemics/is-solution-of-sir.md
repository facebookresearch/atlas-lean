# Kermack–McKendrick solutions solve the switched model at constant modulation

If
`(S, I, R)` solves the Kermack–McKendrick system with transmission rate `β σ`, removal rate `α`
and population size `N` for `t ≥ 0`, then `t ↦ (S t, I t, R t)` solves the control-affine
system with drift `sirDrift α`, input field `sirTransmission σ N` and constant modulation `β`,
started at `(S 0, I 0, R 0)`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Results, Eq. (2) (the SIR model in the form of Eq. (1) with `n = 3`, `m = 1`).
