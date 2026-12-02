# Aggregation and breakage gain

For real populations `n`, kernel `K`, breakage rates `b`
and daughter coefficients `d` on `Fin M` (bin mass `k.val + 1`), the gain in bin `k` is half the
sum over ordered pairs whose masses add to `k.val + 1`, plus `∑ i, d k i * (b i * n i)`.
The factor of one half also applies to diagonal pairs. The coefficient `d k i` multiplies
`b i * n i` in bin `k`; in physical model data it is the mean number of bin-`k` daughters from
a breaking parent in bin `i`. Its contribution vanishes if `b i = 0`.
