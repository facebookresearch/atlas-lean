# First-order birth–death division formula

For birth and death probabilities `β` and
`δ`, `firstOrderDivision β δ i ℓ = f i ℓ / (∑_{ℓ' = 0}^{i} f i ℓ') * ((β - δ) i + 1)`, where
`f i ℓ = [i, ℓ] 2^ℓ (1 - δ / β)^{-ℓ}` and `[i, ℓ] = Nat.stirlingFirst i ℓ`. Lean's conventions
`x / 0 = 0` and `0⁻¹ = 0` apply.

## Sources

- C. Morison, D. Stark and W. Huang, preprint arXiv:2309.06355v3, Eq. (S20) of Proposition S5 (Proposition E of S1 Appendix of PLOS Comput. Biol. 21(7) (2025), e1013241), with `E[N_i]` replaced by `(β - δ) i + 1` as in its proof.
