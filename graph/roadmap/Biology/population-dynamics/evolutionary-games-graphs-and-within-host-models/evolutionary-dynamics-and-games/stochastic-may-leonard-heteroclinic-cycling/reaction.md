# Reactions of the stochastic May–Leonard networks

The index type of the reactions of
`network`: for each species `i : Fin 3`, the five reactions `birth i`, `death i`, `homocidal i`,
`killedByNext i` and `killedBySecond i`, which `network` makes birth `A_i → 2 A_i`, individual
death `A_i → ∅`, homocidal competition `2 A_i → A_i`, and heterocidal competition
`A_i + A_{i+1} → A_{i+1}` and `A_i + A_{i+2} → A_{i+2}` (indices mod 3).

## Sources

- N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Eqs. (6)–(10).
