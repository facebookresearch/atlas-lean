# Walk counts on a rearrangement group

For a group `G` and a finite set `S` of generators
(the rearrangement events), `walkCount S i g` is `α_i(g)`, the number of words
`(s₁, …, sᵢ) ∈ Sⁱ` with `s₁ ⋯ sᵢ = g`. Each word is the sequence of generators applied along the
walk `e → s₁ → s₁ s₂ → ⋯ → s₁ ⋯ sᵢ` of length `i` in the Cayley digraph of `(G, S)`, whose arcs
are `x → x s` for `s ∈ S`.

## Sources

- S. Serdoz, A. Egri-Nagy, J. Sumner, B. R. Holland, P. D. Jarvis, M. M. Tanaka and A. R. Francis, "Maximum likelihood estimates of pairwise rearrangement distances", Journal of Theoretical Biology 423 (2017), 31–40, doi:10.1016/j.jtbi.2017.04.015; arXiv:1602.03962v3, Sections 2 and 3.
