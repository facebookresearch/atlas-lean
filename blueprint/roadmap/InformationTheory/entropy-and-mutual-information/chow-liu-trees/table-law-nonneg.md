# Nonnegativity of the product of pair tables along a dependence forest

Let `τ` be a
dependence forest on a finite type `ι`, let `α i` be types, and let `μ i : α i → ℝ` and
`q j i : α j → α i → ℝ` be real functions with `0 ≤ μ i a` for all `i` and `a`, and
`0 ≤ q j i a b` for all `a` and `b` whenever `j` is the parent of `i`. Then
`0 ≤ τ.tableLaw μ q x` for every `x : ∀ i, α i`.

## Sources

- C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, form this product along a dependence tree from the second-order marginals of a joint law, as an approximating distribution; M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Eq. (3), form it from pair tables given directly. Neither states this bound for arbitrary nonnegative functions.
