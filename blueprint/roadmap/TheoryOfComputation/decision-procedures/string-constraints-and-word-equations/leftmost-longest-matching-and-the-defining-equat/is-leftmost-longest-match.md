# Leftmost and longest matching

For a word `v = v₁ ++ u ++ v₂` over a finite
alphabet `Σ`, the factor `u` is the leftmost and longest matching of the regular expression
`e` in `v` if, when `ε ∉ L(e)`: `u ∈ L(e)`; for every strict prefix `v₁'` of `v₁`, the
word `v.drop v₁'.length` obtained by deleting `v₁'` from the front of `v` is not in
`L(e · Σ*)`; and `u ++ v₂' ∉ L(e)` for every nonempty prefix `v₂'` of `v₂`. When
`ε ∈ L(e)`: `u ∈ L(e)`, `v₁ = ε`, and `u ++ v₂' ∉ L(e)` for every nonempty prefix `v₂'`
of `v₂`. Here `L(e)` is `e.matches'` and `L(e · Σ*)` is `e.matches' * ⊤`, with `Σ*` the
universal language.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", POPL 2018, Definitions 3.1 and 3.3.
