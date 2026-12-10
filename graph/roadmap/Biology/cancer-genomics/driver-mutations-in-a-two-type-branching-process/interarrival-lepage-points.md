# Power-law Poisson points are LePage points

Let `C > 0` and `α > 0`, and let `X` be
power-law Poisson points with the constant scale `C` and index `α` under `P`. Then the gaps
`T = PoissonProcess.interarrival (pointCount (fun _ => C) α X)` between the successive values
`C · X_i^{-α}` are i.i.d. exponential of rate `1`, and almost surely
`X i = (C / S_{i+1})^{1/α}` for every `i`, with `S_{i+1} = T 0 + ⋯ + T i` (`lepagePoints`).

## Sources

- R. LePage, M. Woodroofe and J. Zinn, Ann. Probab. 9 (1981), 624–632; J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), §2.3 and ch. 4.
