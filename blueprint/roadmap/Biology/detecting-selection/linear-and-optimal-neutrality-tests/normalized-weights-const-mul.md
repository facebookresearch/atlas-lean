# The normalized weights ignore constant factors

**The normalized weights ignore constant factors** (Ramos-Onsins et al. 2023,
Section 2.2.2): multiplying the weight functions by nonzero constants `c`, `c'` does not change
the normalized weights. A weight function that diverges like `1 / f` or faster at `f = 0` has a
divergent integral, cut off at the inverse population size `1 / N`, so its normalization depends
on `N`; for Watterson's estimator it is `1 / (f log N)`. That dependence is a constant factor,
which drops out of the normalized weights.
