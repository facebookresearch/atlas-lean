# Dbg Extension

The **de Bruijn labelling extension** of length `k` (Section 2.3): a list of vertices spells the
label of its first vertex followed by the last letter of each later label (`DeBruijn.spell` of the
labels), and the interval `[a, b)` of a path is sent to `[a, b + k - 1)` (the source's
`Ψ_p(i, j) = ⟨i, j + k - 1⟩`).
