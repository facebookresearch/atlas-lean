# Routh–Hurwitz test for a real `3 × 3` matrix

Write the characteristic polynomial of a
real `3 × 3` matrix `A` as `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃`. Then `A` is Hurwitz (every complex eigenvalue
has negative real part) if and only if `Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₃ < Ψ₁ Ψ₂`.

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., Princeton University Press, 2021, §2.2, condition (2.18), for the polynomial; derived here for the matrix from `MetaMathlibExt.routhHurwitzCubic_iff` and `Matrix.charpoly_fin_three`.
