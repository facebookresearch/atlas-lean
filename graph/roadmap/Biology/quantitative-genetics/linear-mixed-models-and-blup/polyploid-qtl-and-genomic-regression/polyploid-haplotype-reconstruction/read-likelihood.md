# Read Likelihood

Likelihood of `r₁` allele-1 reads and `r₂` allele-2 reads given the total depth `r₁ + r₂`:
the binomial mass `(r₁ + r₂).choose r₁ * q ^ r₁ * (1 - q) ^ r₂` with
`q = readProbability K δ d'`.
