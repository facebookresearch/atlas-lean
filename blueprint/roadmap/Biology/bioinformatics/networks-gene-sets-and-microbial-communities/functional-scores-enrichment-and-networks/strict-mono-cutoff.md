# Strict Mono cutoff

For a grid `g` of `K : ℕ` samples with real `min, step > 0`, if `i < j` in `Fin K` then
`g.cutoff i < g.cutoff j`, since `min + i · step < min + j · step`.
