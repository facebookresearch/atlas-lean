# Pattern count of a text

For a finite set `W` of words over an alphabet `α` and a text
`x = x₁ ⋯ xₙ` over `α`, `patternCount W x` is the number of positions `1 ≤ i ≤ n` at which some
word of `W` ends, that is, such that some word of `W` is a suffix of `x₁ ⋯ xᵢ`. Overlapping
occurrences all count, and a position at which several words of `W` end counts once.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Methods, Eq (1).
