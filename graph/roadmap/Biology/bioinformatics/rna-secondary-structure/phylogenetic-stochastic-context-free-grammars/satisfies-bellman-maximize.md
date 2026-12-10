# Maximization algebras with monotone functions satisfy Bellman's principle

Let the answers
form a linear order and the objective return the maximum: `h [] = []` and `h z = [max z]` for
`z ≠ []`. If every function symbol is interpreted by a function monotone in its answer arguments,
`interp f ws xs ≤ interp f ws ys` whenever `xs` and `ys` have equal length and `xs ≤ ys` entry by
entry, then the algebra satisfies Bellman's principle.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, section "In-depth search space analysis" ("it can be easily shown", for the algebra `bpmax` of Figure 5) and the proof of Theorem 1 (for minimization, Bellman's principle amounts to monotonicity); proved here for every signature and all monotone functions.
