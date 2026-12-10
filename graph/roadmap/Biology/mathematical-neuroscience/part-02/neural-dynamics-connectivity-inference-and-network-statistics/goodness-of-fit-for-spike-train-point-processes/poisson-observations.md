# Poisson Observations

Independent Poisson observations on `[0, Tmax]`, represented by finite lists of spike times.
The clocks use the existing homogeneous `IsPoissonProcess`; cumulative intensity supplies
inhomogeneous time. Superposition is the sum of the observations, as in `IsPoissonProcess.add`.
Only the first `count i ω` entries of each list are observed.
