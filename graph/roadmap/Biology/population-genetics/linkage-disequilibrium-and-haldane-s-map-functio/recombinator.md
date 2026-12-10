# Recombinator

A population is a vector `p` of type frequencies on the type space
`X 0 × ⋯ × X n`, a probability distribution when it is nonnegative with total mass `1`. For a
set `G` of links, `recombinator G p` is the product of the marginals of `p` on the blocks into
which the links of `G` cut the sites, `R_G(p)(x) = ∏_{B ∈ blocks G} marginalAt B p x`; for a
probability distribution `p` this is the product measure `(π_{J_0^G} p) ⊗ ⋯ ⊗ (π_{J_{|G|}^G} p)`
of these marginals (von Wangenheim, Baake and Baake 2010, eqs. (2) and (3), where `R_G` is the
composition of the `R_α`, `α ∈ G`, and Proposition 2).
