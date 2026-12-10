# Squared distance to a Walsh partial sum

For `f : {0, 1}^ι → ℝ` with Fourier–Walsh
coefficients `f̂(S)` and a family `K` of subsets of `ι`,

`∑_x (f(x) - ∑_{S ∈ K} f̂(S) χ_S(x))² = 2^{|ι|} ∑_{S ∉ K} f̂(S)²`.

## Sources

- derived here: by the orthonormality of the characters, the difference has the coefficient `0` at `S ∈ K` and `f̂(S)` at `S ∉ K`, and Parseval's identity sums their squares.
