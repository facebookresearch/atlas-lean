# Selection process

A selection process on a finite set `G` of genetic sites, each holding
allele `0` or `1`, assigns to each state `x ∈ {0, 1}^G` a joint probability distribution
`p x α U` over parentage maps `α : G → G` and mutation sets `U ⊆ G`, and satisfies the fixation
axiom: there are a site `g` and parentage maps `α₁, …, αₘ` such that, for every `k` and every
state `x`, `α_k` has positive probability `p_x(α_k) = ∑_U p x α_k U` in state `x`, and
`α₁ ∘ ⋯ ∘ αₘ (h) = g` for every site `h`.

## Sources

- B. Allen, Symmetry in models of natural selection, Journal of the Royal Society Interface 20 (2023), 20230306; numbering of arXiv:2307.06495v1 (the version read): Sections 2.1–2.3, pp. 4–5.
