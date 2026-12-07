# Penalized Estimate

Normal-equation estimate for the criterion
`(1/2) ∑ i, (y i - (D *ᵥ θ) i)^2 + lam ∑ k, (θ k)^2`.
Every coordinate is penalized. At `lam = 0` this is least squares on nonsingular designs;
the matrix inverse gives zero on singular normal equations.
