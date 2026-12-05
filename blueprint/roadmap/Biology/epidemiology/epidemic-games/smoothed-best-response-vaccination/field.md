# Vector field of the SIRV model with logit vaccination decisions

For a state
`x = (S, I, R, V)` (`x 0, x 1, x 2, x 3`) with total `N = S + I + R + V`, `field p x` is
`(A - β S I / N^q - d S - S φ, β S I / N^q - (r + d) I, r I - d R, S φ - d V)`, where
`φ = ϕ s(β I / N^q - α)` and `s = vaccProb k`. Here `N ^ q` is Mathlib's real power `Real.rpow`
(so `0 ^ q = 0` for `q ≠ 0` and `0 ^ 0 = 1`) and division by zero gives `0`.

## Sources

- F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734, system (1), with `φ = ϕ s(W)` and `W = β I / N^q - α` from Section 2.1. Standard; not stated in the cited source: the conventions for `N ^ q` and for division by zero.
