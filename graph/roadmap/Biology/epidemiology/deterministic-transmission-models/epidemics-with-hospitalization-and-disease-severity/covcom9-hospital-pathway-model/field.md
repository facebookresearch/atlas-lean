# Vector field of the CoVCom9 model

For the state
`x = (S, E, I, Q, P, H, C, F, R)` (`x 0 = S`, `x 1 = E`, `x 2 = I`, `x 3 = Q`,
`x 4 = P`, `x 5 = H`, `x 6 = C`, `x 7 = F`, `x 8 = R`), the right-hand side of

`S' = Λ + υ₂Q + τR - f - μS`, `E' = f - π_E E`, `I' = ε₁E - π_I I`,
`Q' = ε₂E - π_Q Q`, `P' = γ₁I + υ₁Q - π_P P`,
`H' = ρ₁P + ηC + δ₂F - π_H H`, `C' = ρ₂P + κ₂H - π_C C`,
`F' = ρ₃P + κ₃H - π_F F`, `R' = γ₂I + κ₁H + δ₁F - τR - μR`,
the source's equations (2.3), with `π_E, …, π_F` as in (3.12). The source prints `υ₂U` in
(2.3a) and `δ₂Q` in (2.3f); the field uses `υ₂Q` and `δ₂F`, the outflows of (2.3d) and (2.3h),
as (3.11) and (3.14) do.
