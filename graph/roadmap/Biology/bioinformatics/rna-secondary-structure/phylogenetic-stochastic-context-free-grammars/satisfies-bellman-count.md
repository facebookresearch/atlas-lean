# The counting algebra satisfies Bellman's principle

The counting algebra has answers in `ℕ`,
interprets every function symbol as the product of its answer arguments, so that every tree has the
value `1`, and has the objective `h [] = []` and `h z = [z₁ + ⋯ + z_r]` for `z = [z₁, …, z_r] ≠ []`.
Over every signature it satisfies Bellman's principle.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, section "In-depth search space analysis", where the counting algebra of Figure 5 is said to satisfy Bellman's principle; proved here for every signature.
