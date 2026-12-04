# Has Deriv At fast Field voltage

Fix a natural exponent `M`, a real current `I` and a real gate `n`. At every real
voltage `E`, the derivative of `fastField M I n` with respect to voltage is
`-1 + 2 * (3/2 - n^M) * (2 * E - 3 * E^2 / 4)`, the layer Jacobian in (3.6) of
Gonzalez Herrero et al. (2021).
