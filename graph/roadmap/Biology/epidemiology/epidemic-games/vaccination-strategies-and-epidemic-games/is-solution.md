# Solution of the two-type distancing epidemic

The families `S j u t` and `I j u t`
solve the system on `[0, T]` for the action distributions `μ`: for every type `j` and action
`u ∈ [u_m, u_M]`, `S j u 0 = 1 - I₀`, `I j u 0 = I₀`, and for `t ∈ [0, T]`,
`S' = -r u S I^f` and `I' = r u S I^f - α j I` (derivatives within `[0, T]`), where
`I^f(t) = ∑ⱼ ∫ u I j u t dμ j` (`freeInfected`), whose integrands are required to be
integrable for `t ∈ [0, T]`.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 2, equations (1)–(3).
