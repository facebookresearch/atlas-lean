# No maximum likelihood estimate among positive rates for a zero count

Let `T > 0` be an
exposure and `X` a count, Poisson with mean `r * T`. Over positive rates `r > 0` only, the
likelihood `r ↦ poissonLik (r * T) X` has a maximizer if and only if `X > 0`.
