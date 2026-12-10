# Concatenating alignments of consecutive blocks

Assume nonnegative weights
(`h.Nonneg`) and a constant `κ ≤ 1` such that reading any column `c` after any column `p`
weighs at least `κ` times reading `c` at the beginning
(`κ * toAutomaton.weight none c ≤ toAutomaton.weight (some p) c`). Then for all sequences
`x₁`, `y₁`, `x₂`, `y₂`,
`κ * (likelihood x₁ y₁ * likelihood x₂ y₂) ≤ likelihood (x₁ ++ x₂) (y₁ ++ y₂)`.
