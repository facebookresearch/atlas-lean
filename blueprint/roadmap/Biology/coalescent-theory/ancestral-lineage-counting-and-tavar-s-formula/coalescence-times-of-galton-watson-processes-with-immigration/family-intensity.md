# Family Intensity

The measure on the positive half-line with density
`ENNReal.ofReal (γ / r * exp (-(2 * r / sigmaSq)))` against Lebesgue measure, and zero outside
that half-line. Thus the implemented density is the nonnegative part of the displayed real
expression. For `sigmaSq > 0` and `γ ≥ 0` it is `γ exp(-2r/sigmaSq)/r dr`; for `γ < 0` the
measure is zero. Real division is totalized also at `sigmaSq = 0`. In the source model both
parameters are positive: the intensity is sigma-finite but its total mass is infinite.
