# State indices

A state is `x : Idx → ℝ` with infected classes first:
`x (.inl 0) = I_f`, `x (.inl 1) = I_m`, and `x (.inr (.inl 0)) = S_f`, `x (.inr (.inl 1)) = V_f`,
`x (.inr (.inr 0)) = S_m`, `x (.inr (.inr 1)) = V_m`.

## Sources

- Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75, Section 2.1.
