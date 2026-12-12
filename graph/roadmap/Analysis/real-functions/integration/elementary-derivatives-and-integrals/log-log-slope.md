# Slope on log–log axes

For `f : ℝ → ℝ` and `s : ℝ`,
`logLogSlope f s = deriv (fun u => Real.log (f (Real.exp u))) (Real.log s)`, the derivative of
`log f` with respect to `log s`, written `d log f / d log s`. Lean conventions: the point is
`Real.log s`, which is `Real.log |s|` (and `0` at `s = 0`); `Real.log 0 = 0`; and `deriv` is `0`
where the function is not differentiable.

## Sources

- Open2C (N. Abdennur et al.), "Cooltools: enabling high-resolution Hi-C analysis in Python", PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected", paragraphs 1–2 (the shape of `P(s)`, quantified with its derivative).
