# Candidate Lyapunov function of the normalized SIRS model with disease mortality

For
parameters `P` and a transmission rate `𝓑`, with `Î = endemicI P 𝓑`, `R̂ = endemicR P 𝓑` and
`a = 𝓑 / (γ + δ R̂)` (`lyapunovWeight`), `V(I, R) = (I - Î) + Î log (Î / I) + (a / 2) (R - R̂)²`.
The definition takes any real `I` and `R`, with Lean's conventions `x / 0 = 0`, `log 0 = 0` and
`log x = log |x|`.

## Sources

- J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953, Section III.C, equation (12), with `a := β* / (γ + δ R*)`. The point `(I*, R*)` of (12) is taken here, at `β* = 𝓑`, to be `(Î_𝓑, R̂_𝓑)` from equation (15) of Section III.D.
