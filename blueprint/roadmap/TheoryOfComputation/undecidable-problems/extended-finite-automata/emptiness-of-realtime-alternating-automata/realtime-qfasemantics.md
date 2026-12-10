# Realtime QFASemantics

The semantics of a realtime QFA `M`: a density for each list of extended symbols read so
far, starting from the initial basis projector and updated by `ρ ↦ ∑ E ρ E†` over the Kraus
family of each symbol read, each positive semidefinite with trace one; the acceptance
probability `p(w)`, a real number in `[0, 1]` equal to the trace of the accepting projection
times the density after reading `⊢w⊣` (`extendInput`); the nondeterministic language
`{w | 0 < p(w)}`; and the universal language `{w | p(w) = 1}`.
