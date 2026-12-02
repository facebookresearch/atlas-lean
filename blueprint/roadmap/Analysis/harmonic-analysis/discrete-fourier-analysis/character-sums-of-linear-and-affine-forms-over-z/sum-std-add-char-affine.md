# Sum std Add Char affine

The character sum of an affine form, for a positive modulus `N` and a finite index type
`ι`: summing `stdAddChar (b + ∑ i, c i * z i)` over all `z : ι → ZMod N` gives
`stdAddChar b * N ^ card ι` when the coefficient vector `c` vanishes and `0` otherwise;
the constant term factors out of `sum_stdAddChar_dot`.
