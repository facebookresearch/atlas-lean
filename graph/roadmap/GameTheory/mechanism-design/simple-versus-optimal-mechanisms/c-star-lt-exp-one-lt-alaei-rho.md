# `C* < 2.6202 < e < ρ`, and `ρ` exceeds `C*` by more than `0.08`

**`C* < 2.6202 < e < ρ`, and `ρ` exceeds `C*` by more than `0.08`.** Here
`C* = cStar`, `e = Real.exp 1`, and `ρ = ExAnteRelaxation.alaeiRho`. These are statements
about three real numbers, not about revenue ratios in a particular auction.

## Sources

- Unit 12, Problem 12.1 of *Simple versus optimal mechanisms*. The integral definition is from Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Theorem 1; `ρ` is the author-version constant of Alaei et al., arXiv:1507.02615v1. The proof combines `cStar_mem`, Mathlib's lower bound on `e`, and the independent bounds `ExAnteRelaxation.exp_one_lt_alaeiRho` and `ExAnteRelaxation.alaeiRho_mem`.
