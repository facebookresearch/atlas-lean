# Value of a tree in an evaluation algebra (algebraic dynamic programming)

The value `ε(t)`
of a tree, computed bottom-up: `ε(node f ws [t₁, …, t_k]) = interp f ws [ε(t₁), …, ε(t_k)]`.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, section "Objective".
