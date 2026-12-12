# Critical pairs of a string rewriting system

For a set `R` of rules, a critical pair is
the pair of words to which a word made of two overlapping left sides rewrites in its two ways.
Either a nonempty word `a` is a suffix of a left side `x a` and a prefix of a left side `a y`,
with rules `(x a, r₁)` and `(a y, r₂)`, and the pair is `(r₁ y, x r₂)`; or a left side `l` of a
rule `(l, r₂)` occurs in the left side of a rule `(x l y, r₁)`, and the pair is
`(r₁, x r₂ y)`.

## Sources

- R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993, §2.3 "Testing for Local Confluence", pp. 50–52, which takes both kinds.
- S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A path-deformation framework for determining weighted genome rearrangement distance", arXiv:2008.05560 (2020), Definition 5.5, which takes only the first kind.
