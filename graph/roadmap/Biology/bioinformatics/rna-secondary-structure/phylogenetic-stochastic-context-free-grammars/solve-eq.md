# Bellman's principle lets the yield parser apply the objective at every step

If the
evaluation algebra satisfies Bellman's principle, then for every recursion depth `n`, nonterminal
`v` and word `u`, `G.solve alg n v u = h [ε(t) | t ← G.candidates n v u]`, where
`G.candidates n v u` is the list of trees that the same recursion builds without the objective, with
the function symbols building nodes instead of being evaluated.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, paragraph after Definition 2, where it is stated without proof; proved here.
