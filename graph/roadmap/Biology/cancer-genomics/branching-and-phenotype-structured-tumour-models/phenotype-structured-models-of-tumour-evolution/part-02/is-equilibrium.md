# Equilibrium of the phenotype-structured model under a constant dose

A function
`n : ℝ → ℝ` is an equilibrium when it is smooth (`C^∞`), integrable, every derivative
`iteratedDeriv q n` (`q = 0, 1, 2, …`) tends to `0` along `cocompact ℝ` (that is, as `|x| → ∞`),
and

$$\beta\, n''(x) + R\big(x, \textstyle\int n, C\big)\, n(x) = 0 \quad\text{for every } x,$$

where `R = fitness γ η d C`, `∫ n = totalNumber n` and `n'' = iteratedDeriv 2 n`.

## Sources

- T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell populations through the mathematical lens of phenotype-structured equations", *Biology Direct* 11 (2016), 43, Methods, Eqs. (3)–(4) and (6)–(7); Appendix 1, Eq. (20). https://doi.org/10.1186/s13062-016-0143-4
