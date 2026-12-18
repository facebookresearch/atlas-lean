# Essential calls in both replicates

For a rejection rule
`reject : ℝ → (Fin m → ℝ) → Finset (Fin m)`, a level `α`, mixing laws `ν₁` and `ν₂` fitted to
two replicates, site numbers `N` and read totals `n₁` and `n₂`,
`essentialCalls reject α ν₁ ν₂ N n₁ n₂` is the set of genes in both
`reject α (genePValues ν₁ N n₁)` and `reject α (genePValues ν₂ N n₂)`. The source takes
`α = 0.05` with `reject = holmRejections` (maximal stringency) or `reject = bhRejections` (high
stringency) and phrases the call as an adjusted p-value below `α`; the base rejection sets use
non-strict thresholds `≤`.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080, Materials and Methods and SI Appendix, "Calling essential genes".
