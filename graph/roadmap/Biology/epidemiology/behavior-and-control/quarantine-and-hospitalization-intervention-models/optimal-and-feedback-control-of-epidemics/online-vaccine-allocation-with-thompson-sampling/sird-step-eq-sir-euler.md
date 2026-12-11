# Sird Step eq sir Euler

If for every region `i` the functions `S_i`, `I_i`, `R_i` solve the SIR system for `t ≥ 0` with
rates `β_i`, `γ_i` and total population one (`SIR.IsSolution`), then the SIRD step of their values
at `t = 0` is `S_i(0) + S_i'(0) + E_i(S(0))`, `I_i(0) + I_i'(0) + E_i(I(0))` and
`R_i(0) + (1 - λ_i) R_i'(0) + E_i(R(0))`, where `E` is the mobility exchange and `λ_i` the
mortality: an Euler step of the SIR system with a survival factor on recovered removals. It
identifies derivatives, not the solution's values one period later.
