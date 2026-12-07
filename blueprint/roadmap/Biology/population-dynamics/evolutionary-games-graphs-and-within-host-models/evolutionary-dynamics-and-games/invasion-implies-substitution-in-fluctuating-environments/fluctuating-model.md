# Fluctuating Model

The population and feedback equations driven by an autonomous external Itô diffusion.
`flow` uses physical time. The algebraic equation is solved by `environment`, so initial
states specify only the differential coordinates. The diffusion equation is expressed by
convergence in probability of left-endpoint Itô sums; the Brownian increments are independent
of the past of both the noise and the population. Smooth coefficients and global continuous
solutions make the usual regularity and nonexplosion requirements explicit.
