# Parameters of the multigroup adaptive NIMFA model

**Parameters of the multigroup adaptive NIMFA model** for communities of equal size indexed
by `ι`: curing rates `δ_i > 0`; infection rates `β_ij` from community `j` to community `i`,
forming an irreducible matrix (`Matrix.IsIrreducible`: every `β_ij ≥ 0`, and for all `i, j` there
is a chain `i = k₀, …, k_m = j` with `m ≥ 1` and every `β_{k_l k_{l+1}} > 0`); link-breaking rates
`ζ_ij > 0` and link-creation rates `ξ_ij > 0` of the links from community `j` to community `i`;
and awareness functions `f^br_ij` (link breaking) and `f^cr_ij` (link creation) of the triple
`(y_i, y_j, ȳ)` of two local prevalences and the mean prevalence, nonnegative on `[0, 1]³`, with
`ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0` for all `i, j`. Achterberg, Sensi and Sottile (2025,
Section 2) take the rates `δ_i`, `β_ij`, `ζ_ij`, `ξ_ij` nonnegative, `β` irreducible and the
awareness functions nonnegative on `[0, 1]³`, and from then on `f^br_ij` non-decreasing and
`f^cr_ij` non-increasing, which this formalization assumes only in item 5 of
`reproductionNumber_and_equilibria`; the positivity of `δ_i`, `ζ_ij` and `ξ_ij` and the condition
`ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0` are assumptions of this formalization.
