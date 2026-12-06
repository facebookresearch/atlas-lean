# Product of clamped pair tables along a fingerprint tree network

For a dependence forest
`τ` on a finite type `ι` and reals `p i` and `c j i`, `jointLaw τ p c x`, for `x : ι → Bool`, is
`τ.tableLaw μ q x` with `μ i b = p i` for `b = true`, `μ i b = 1 - p i` for `b = false` and
`q j i = clampedTable (p j) (p i) (c j i)`: the product over the `i : ι` of `μ i (x i)` when `i`
has no parent and of `clampedTable (p j) (p i) (c j i) (x j) (x i) / μ j (x j)` when `j` is the
parent of `i`, a quotient by `0` being `0`.

## Sources

- M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Section 3, Eq. (3), with the tables of Eqs. (4) and (6).
