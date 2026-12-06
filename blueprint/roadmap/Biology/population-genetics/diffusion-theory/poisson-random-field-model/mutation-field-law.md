# Mutation Field Law

The finite-population field law at a fixed horizon. The mutation count is
Poisson with mean `N * θ * t`. Conditional on the count, arrivals are uniform
in `[0,t]`, independent of independent diffusion marks started at `1/N`.
Samples retain fixed alleles; lost alleles have zero marks, ignored by tests
vanishing at zero. At time zero the sample is empty;
the population-size interpretation uses `N > 0`.
