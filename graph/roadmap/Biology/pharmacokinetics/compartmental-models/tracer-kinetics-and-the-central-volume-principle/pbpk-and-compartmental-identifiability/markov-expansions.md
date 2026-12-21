# Bellman–Åström Markov expansions for compartmental LTI structures

Let `n, m, k, p > 0`,
let `S` be a compartmental LTI structure, and let `θ ∈ Θ` with zero initial state `x₀(θ) = 0`.
With Markov parameters `M_r(θ) = C(θ) A(θ)^r B(θ)`, impulse response
`H(t; θ) = C(θ) e^{t A(θ)} B(θ)`, and transfer evaluation `W(s; θ) = C(θ)(sI - A(θ))⁻¹B(θ)`
at complex `s` (with `C`, `A`, `B` coerced to complex matrices):
the impulse response is the entry-wise sum `H(t) = ∑ M_r t^r / r! ` for every real `t`;
each Markov parameter is the entry-wise `r`-th time derivative `M_r = H^{(r)}(0)` at `0`;
and for complex `s` with `‖s‖ > ρ(A(θ))` (the spectral radius over `ℂ`, a bound implied by
every operator-norm bound `|s| > ‖A(θ)‖`, by `spectrum.spectralRadius_le_nnNorm`), the transfer
evaluation is the entry-wise Laurent sum `W(s) = ∑ M_r s^{-(r+1)}` at infinity.

## Sources

- R. Bellman and K. J. Åström, "On structural identifiability", Mathematical Biosciences 7(3–4) (1970), 329–339, Section 2 (Markov parameters `C A^r B`), https://doi.org/10.1016/0025-5564(70)90132-X; C. Cobelli and J. J. DiStefano III, "Parameter and structural identifiability concepts and ambiguities: a critical review and analysis", American Journal of Physiology-Regulatory, Integrative and Comparative Physiology 239(1) (1980), R7–R24, https://doi.org/10.1152/ajpregu.1980.239.1.R7.
