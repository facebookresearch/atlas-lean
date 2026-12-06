# Thinned Poisson Point Process

The law obtained from the finite-intensity mixed-binomial construction by independently
retaining each point `x i` with probability `ρ (x i)`, conditional on the entire tuple `x`.
The product of Bernoulli laws specifies conditional independence of the marks. The weights
are the unnormalized mixed-binomial weights used by `poissonPointProcess`: for positive total
mass they equal the Poisson weights divided by `μ₀ univ ^ n`. At zero total mass only the empty
tuple contributes. Restricting the marked counting measure preserves multiplicities.
