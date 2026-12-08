# Yield parser applying the objective at every step (algebraic dynamic programming)

`G.solve alg n v u` is the list of answers that the yield parser computes for the nonterminal `v`
and the word `u` with recursion depth `n`. For depth `n + 1` it goes through the productions
`v → f(σ₁, …, σₖ) with P` in order and, for each, through the cuts of `u` into `k` consecutive
pieces `y₁, …, yₖ`, shortest first piece first, on which `P` holds and whose terminal items accept
their pieces. For such a cut, with `ws` the pieces of the terminal items and `v₁, …, v_j` the
nonterminal items with pieces `y'₁, …, y'_j`, it lists
`[interp f ws [x₁, …, x_j] | x₁ ← G.solve alg n v₁ y'₁, …, x_j ← G.solve alg n v_j y'_j]`.
It concatenates these lists and applies the objective `h` to the result. For depth `0` it is
`h []`.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, paragraph after Definition 2.
