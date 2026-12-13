# Ventilation Power

The mechanical power of breathing, `P(A, T) = A² S₀² T / (2 π² C) · (1 + π² R C / T)`, for
tracheal velocity `u₀(t) = A sin(2πt/T)` with amplitude `A`, period `T`, tracheal area `S₀`, airway
resistance `R` and compliance `C`: elastic power `A² S₀² T / (2 π² C)` with passive expiration plus
viscous power `R A² S₀² / 2`. Noël and Mauroy (2019), Equation (5), define it for positive `A`, `T`,
`S₀`, `R` and `C`. Here every parameter is a real number, and a quotient with zero denominator is
read as `0`, so `P = 0` when `T = 0` or `C = 0`.

## Sources

- F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model of the Human Lung", Frontiers in Physiology 10 (2019), 488, https://doi.org/10.3389/fphys.2019.00488, Section 2.6, Equation (5).
