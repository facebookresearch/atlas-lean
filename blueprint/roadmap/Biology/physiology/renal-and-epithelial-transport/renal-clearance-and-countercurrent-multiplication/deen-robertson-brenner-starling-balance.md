# Deen–Robertson–Brenner Starling balance

**Deen–Robertson–Brenner Starling balance** (Deen, Robertson and Brenner 1972):
parametrize an idealized glomerular capillary by dimensionless axial distance `x ∈ [0, 1]`
from the afferent to the efferent arteriole. Fix an ultrafiltration coefficient `Kf > 0`,
a constant transcapillary hydrostatic pressure difference `deltaP > 0`, an entering
plasma flow `Qp 0 > 0` and protein concentration `Cp 0 > 0`, and a strictly increasing
`C¹` oncotic pressure law `oncotic : (0, ∞) → (0, ∞)` with `oncotic (Cp 0) < deltaP`.
For a positive axial plasma flow `Qp` on `[0, 1]` satisfying the Starling flux equation
`dQp/dx = -Kf * (deltaP - oncotic (Cp x))` together with protein conservation
`Qp x * Cp x = Qp 0 * Cp 0` (zero protein permeability of the glomerular barrier), the
single-nephron glomerular filtration rate is
`sngfr Qp = Qp 0 - Qp 1 = Kf * ∫₀¹ (deltaP - oncotic (Cp x)) dx`, and the filtration
fraction is `filtrationFraction Qp = sngfr Qp / Qp 0`.

The flux equation is stated with `HasDerivAt` on `[0, 1]`; continuity of `Cp` on
`[0, 1]` is supplied as the source's standard regularity (the source treats the axial
profiles as smooth).

## Sources

- W. M. Deen, C. R. Robertson, and B. M. Brenner, "A model of glomerular ultrafiltration in the rat", American Journal of Physiology 223(5) (1972), 1178–1183, https://doi.org/10.1152/ajplegacy.1972.223.5.1178; J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology, 2nd ed., Springer (2009), Chapter 17, https://doi.org/10.1007/978-0-387-79388-7.
