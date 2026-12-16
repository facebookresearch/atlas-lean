# Restricted matching is not approximable over a binary alphabet unless P = NP

**Restricted matching is not approximable over a binary alphabet unless P = NP** (Theorem 3).
Let `A` be a polynomial-time computable map (`IsPolyTime`) from encoded instances over `Bool` to
lists of numbers such that, on every compatible encoded instance `i`, `A i` lists the vertices of a
restricted approximate matching of the query of `i`, requiring some number of edit operations. Then
`Cslib.Complexity.NP ⊆ Cslib.Complexity.P`.

## Sources

- R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate matching", arXiv:2001.01961 (2020), Section 3.2, Theorem 3.
