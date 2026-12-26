# Restricted matching is not approximable with labels of length one unless P = NP

**Restricted matching is not approximable with labels of length one unless P = NP** (Theorem 3).
Let `A` be a polynomial-time computable map (`IsPolyTime`) from encoded instances over `ℕ` to lists
of numbers such that, on every compatible encoded instance `i` with labels of length one, `A i`
lists the vertices of a restricted approximate matching of the query of `i`, requiring some number
of edit operations. Then `Cslib.Complexity.NP ⊆ Cslib.Complexity.P`. An approximation algorithm for
String to Graph Restricted Approximate Matching with any factor returns such a matching whenever one
exists.

## Sources

- [R. Dondi, G. Mauri and I. Zoppis, *Complexity Issues of String to Graph Approximate Matching* (arXiv:2001.01961v1, §3.2, Theorem 3, p. 7)][dondi2020complexityv1], which proves inapproximability for labels of length one via Theorem 1's $h$-Path reduction; the direct reduction from SAT via directed Hamiltonian path with uniform vertex label `[0]` is formalized here.
