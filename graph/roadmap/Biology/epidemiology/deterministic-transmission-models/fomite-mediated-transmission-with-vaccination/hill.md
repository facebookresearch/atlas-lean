# Hill

The Hill response in Eq. (1), `C^n / (C^n + κ^n)`, models concentrations `C ≥ 0`
with `κ > 0`. The formula extends to real inputs for differentiation at zero. Lean's division
returns zero at a zero denominator; for odd `n` and `κ > 0` the underlying rational
function has a pole at `C = -κ`.
