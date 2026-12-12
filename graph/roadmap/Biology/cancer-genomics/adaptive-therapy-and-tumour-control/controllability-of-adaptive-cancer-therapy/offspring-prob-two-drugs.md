# Offspring probabilities for two drugs

For any parameters with two drugs, writing
`n₁ = n {0}`, `n₂ = n {1}` and `n₁₂ = n univ`: the offspring of a type-`00` cell has type `10`,
`01`, `11` with probabilities `u n₁`, `u n₂`, `u n₁₂` and type `00` with probability
`1 - u (n₁ + n₂ + n₁₂)`; the offspring of a type-`10` cell has type `11` with probability
`u (n₂ + n₁₂)` and type `10` with probability `1 - u (n₂ + n₁₂)`; the offspring of a type-`01`
cell has type `11` with probability `u (n₁ + n₁₂)` and type `01` with probability
`1 - u (n₁ + n₁₂)`; and the offspring of a type-`11` cell has type `11`.

## Sources

- I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747, Materials and methods, "Model".
