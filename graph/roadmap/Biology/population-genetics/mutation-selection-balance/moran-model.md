# The Moran model of size `N`

**The Moran model of size `N`** with selection rate `s`, mutation rate `u` and probability
`ν₀` that a mutation produces type `0`, given nonnegative rate constants `h`: the stochastic
reaction network `moranNetwork` with the mass-action propensities of `moranRate s u ν₀` at system
size `N`. For `N > 0`, with `z₀` fit and `z₁` unfit individuals, an offspring of type `1` replaces
an individual of type `0` at rate `z₀ z₁ / N`, an offspring of type `0` replaces one of type `1` at
rate `(1 + s) z₀ z₁ / N`, and the type changes by mutation from `0` to `1` at rate `u ν₁ z₀` and
from `1` to `0` at rate `u ν₀ z₁` (`moranModel_propensity`).
