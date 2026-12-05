# Pair tables of a fingerprint tree network with given marginals

For reals `p` and `p'`, a
table `q : Bool → Bool → ℝ` is a pair table with marginals `p` and `p'` when its four entries lie
in `[0, 1]` and sum to `1`, `q true true + q true false = p` and `q true true + q false true = p'`;
`q a b` is its entry at the values `a` and `b`, with `true` for `1`. Compare
`MathlibExt.Probability.FiniteTransport.IsCoupling` of the weight vectors
`b ↦ if b then p else 1 - p` and `b ↦ if b then p' else 1 - p'`, and
`MetaMathlibExt.two_by_two_cell_bounds`.

## Sources

- M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Section 3, Eq. (4) and the requirement that the four entries lie in `[0, 1]`.
