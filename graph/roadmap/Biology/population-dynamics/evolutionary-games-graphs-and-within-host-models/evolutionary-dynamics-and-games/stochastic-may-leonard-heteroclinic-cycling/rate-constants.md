# Rate constants of the stochastic May–Leonard networks

For a birth rate `b`, a death rate
`d`, competition coefficients `α`, `β` and a system size `Ω`: `b` for each birth, `d` for each
individual death, `(2 / Ω) / 2` for each homocidal competition, and `α / Ω` and `β / Ω` for the
heterocidal competitions with species `i + 1` and `i + 2`. They are rate constants for the
falling-factorial propensity `κ_r ∏_s x_s (x_s - 1) ⋯ (x_s - src_s + 1)` of
`SystemsBiology.propensity`; the source gives the homocidal reaction the rate constant `2 / Ω`
for the propensity `c N_i (N_i - 1) / 2`, and both conventions give `N_i (N_i - 1) / Ω`. The
general variance model is `rateConstants (r + d) d α β Ω`, and the minimal model, with no
individual death and `b = r`, is `rateConstants r 0 α β Ω`. Lean's `x / 0 = 0` applies when
`Ω = 0`.

## Sources

- N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Eqs. (6)–(14) and Appendix A, Eq. (A5).
