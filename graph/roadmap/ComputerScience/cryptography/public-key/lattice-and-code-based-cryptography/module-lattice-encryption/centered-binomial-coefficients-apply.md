# Joint coefficient masses

For a finite index type `ι` with decidable equality, positive
`η`, and any natural modulus `q`, draw a uniform array of pairs of `η`-bit blocks (each block
encoded by the subset of its one positions). Cast each signed count difference to `ZMod q`. The
mass at a vector `x : ι → ZMod q` is the product of the corresponding masses of `centeredBinomial η`
pushed forward by that cast. At `q = 0`, `ZMod 0` is `ℤ` and the cast leaves the integers unchanged.
For an empty index type, the unique vector has mass one (the empty product).

For `ι = Fin n` with positive `n` and `q`, these vectors can be read as coefficient lists for
`ℤ_q[X]/(X^n + 1)`, as in FIPS 203, §4.2.2, Algorithm 8. The equality is about vector masses;
it does not identify vectors with quotient-ring elements or formalize quotient-ring operations.
