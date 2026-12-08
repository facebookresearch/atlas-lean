# The Atserias–Müller reduction from SAT to resolution proof size

For every `ε > 0`,
a polynomial-time map from 3-CNF formulas to CNF formulas has the following gap. If `F` is
satisfiable, `G F` has a resolution refutation shorter than `r ^ (1 + ε)`, where
`r = setSize (G F)`. If `F` is unsatisfiable, every resolution refutation of `G F` is longer
than `2 ^ (r ^ (1 / (2 + ε)))`. The latter condition allows a satisfiable output, corresponding
to infinite minimum refutation length. Taking `ε = 1` supplies positive constants `c = 2`
and `d = 3` for the unrefined existence statement.

Here 3-CNF means at most three distinct literals per clause, as in the source. Formulas are
represented by lists, interpreted as sets for size and width; polynomial time uses the
canonical binary encodings of natural numbers, Booleans, products, and lists. The map is
extended to all CNF inputs, with the gap required only on 3-CNF inputs. This declaration
states the existence of a reduction; the concrete relativized refutation encodings are
separate constructions.

## Sources

- A. Atserias and M. Müller, *Automating resolution is NP-hard*, FOCS 2019; J. ACM 67 (2020), arXiv:1904.02991, Theorem 2, Lemmas 4, 10, and 11, and Sections 6–7.
