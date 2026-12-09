# L¹ distance from the empirical frequencies of a sample to a vector

For a finite type
`α` with decidable equality, a sample `x : Fin n → α` and `q : α → ℝ`, this is
`∑ a, |empFreq x a - q a|`, where `empFreq x a = #{i | x i = a} / n`; when `n = 0` every
empirical frequency is `0`, so the value is `∑ a, |q a|`.

## Sources

- T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, *Inequalities for the L1 deviation of the empirical distribution*, HP Laboratories technical report HPL-2003-97 (R.1) (2003), Section 1, the empirical distribution (1) and the `L1` distance.
