# Common Knowledge Stages

The operator `E_G` and the finite stages `Xₖ` of the common-knowledge
iteration for an epistemic model `M`, a finite enumeration `W` of worlds, a
finite enumeration `G` of agents, and a set `S` of worlds: `E_G(X)` holds at
exactly the worlds `w ∈ W` all of whose `G`-successors in `W` lie in `X`,
`X₀ = S`, and `Xₖ₊₁ = S ∩ E_G(Xₖ)`. Both `E_G` and the stages preserve
decidability, so the step is computable by scanning `W` and `G`.
