# Product of pair tables along a dependence forest

Let `τ` be a dependence forest on a
finite type `ι`, let `α i` be types, and let `μ i : α i → ℝ` and `q j i : α j → α i → ℝ` be real
functions for `i j : ι`. Then `tableLaw τ μ q` is the function `x ↦ ∏_i f_i(x)` of
`x : ∀ i, α i`, where `f_i(x) = μ i (x i)` when `i` has no parent and
`f_i(x) = q j i (x j) (x i) / μ j (x j)` when `j` is the parent of `i`, a quotient by `0` being
`0`.

## Sources

- C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, whose product of second-order conditional laws along a dependence tree has this form; M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Eq. (3), which forms it from pair tables given directly.
