# Solution of an algebraic dynamic programming instance

An ADP problem is specified by a
signature `S` over an alphabet `A`, a tree grammar `G` over `S` and an `S`-evaluation algebra `alg`
(Definition 1); an instance is a word `w` over `A`. A list of answers `y` solves the instance if
`y = h [ε(t₁), …, ε(t_r)]` for a list `t₁, …, t_r` of the trees of the search space `𝒢(w)`, each
listed exactly once, in some order. No time or space bound is part of this predicate.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, Definition 1.
