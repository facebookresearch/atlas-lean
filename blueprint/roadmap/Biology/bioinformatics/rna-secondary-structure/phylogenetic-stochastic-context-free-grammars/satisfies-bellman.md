# Bellman's principle (algebraic dynamic programming)

An evaluation algebra satisfies
Bellman's principle if, for every function symbol `f`, every list `ws` of terminal arguments and
every list `[z₁, …, z_k]` of answer lists, with as many entries as `f` has terminal and answer
arguments respectively,

`h [f(ws, x₁, …, x_k) | x₁ ← z₁, …, x_k ← z_k] = h [f(ws, x₁, …, x_k) | x₁ ← h z₁, …, x_k ← h z_k]`,

and if `h (z ++ z') = h (h z ++ h z')` for all answer lists `z` and `z'`. Here `++` is list
concatenation, `←` list membership, and the comprehension runs over `x₁` outermost (`cart`); the
terminal arguments are fixed, as they are not answers.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, Definition 2.
