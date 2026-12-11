# A step of Knuth–Bendix completion of a string rewriting system

For a relation `gt` on
words, a set `R` of rules takes a step to `R ∪ {(s, t)}` when some critical pair `(p, q)` of `R`
has no common reduct, `s` and `t` are reducts of `p` and `q`, in either order, by zero or more
steps of `R`, and `gt s t`.

## Sources

- S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A path-deformation framework for determining weighted genome rearrangement distance", arXiv:2008.05560 (2020), Section 5.2, which resolves a critical pair `(u, v)` by the rule `u → v` if `u > v` and `v → u` otherwise.
- R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993, §2.4 "The Knuth–Bendix Completion Procedure", pp. 52–57.
