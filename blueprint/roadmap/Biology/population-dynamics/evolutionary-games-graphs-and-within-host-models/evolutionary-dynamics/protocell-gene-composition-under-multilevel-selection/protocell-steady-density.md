# Protocell Steady Density

Unnormalized steady-state density for the fast–slow protocell PDE:
`x ^ ((λ / s) * (1 - η) - θ - 1) * (1 - x) ^ (θ - 1) * exp(-λ * η * x / s)`.
In the coexistence regime `λ * (1 - η) > s * θ` with `θ > 0`, both power exponents
exceed `-1`, so this is integrable on `(0, 1)`.
