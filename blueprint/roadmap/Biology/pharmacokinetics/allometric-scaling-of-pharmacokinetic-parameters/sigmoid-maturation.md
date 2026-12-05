# Sigmoid Maturation

The sigmoid maturation function `f_sigmoid(x; E50, λ) = x ^ λ / (x ^ λ + E50 ^ λ)`
for a covariate `x` (postmenstrual age, or postnatal age plus 40 weeks),
half-maturation value `E50` and steepness `λ`. This is the Hill/`Emax` fraction; the
intended domain is `x ≥ 0`, `E50 > 0` and `λ > 0`.
