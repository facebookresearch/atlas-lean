# Vg Extension

The **variation-graph labelling extension** (Section 2.4): a list of vertices spells the
concatenation of its labels, and the interval `[a, b)` of a path `p` is sent to `[s_a, s_b)`, where
`s_j = prefixLength G p j` (the source's `Ψ_p(i, j) = ⟨s_{i-1} + 1, s_j⟩`).
