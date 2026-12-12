# Shifting does not raise the virtual quantile

If `r` is concave on `[0, 1]` and
nondecreasing on `[0, a]`, `a < 1` and `0 ≤ z ≤ a`, then
`virtualQuantile (shift r a z) x ≤ virtualQuantile r x` for every `x > 0`. For the virtual law of
a concave curve this is the upper tail including equality, `Pr[∂₊r(U) ≥ x]`, for a uniform
quantile `U` (`virtualLaw_real_Ici`).

Analysis II(c) states `1 ≥ D̄ᵢ(x) ≥ Dᵢ(x)` for `x > 0` for buyers transformed using their
monopoly quantiles `qᵢ` and Algorithm 4's chosen `zᵢ`. Here `a` and `z` are supplied, and the
inequality compares inclusive upper tails. Their complements are the strict CDFs `Pr[Φ < x]`
(`virtualLaw_real_Iio`). If one uses the usual right-continuous CDF `G(x) = Pr[Φ ≤ x]`, the
inclusive upper tail is `1 - G(x⁻)`, not `1 - G(x)` at an atom.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, fact (c) of Analysis II.
