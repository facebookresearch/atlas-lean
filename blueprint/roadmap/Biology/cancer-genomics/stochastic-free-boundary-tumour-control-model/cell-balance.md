# Cell balance of the deterministic transport equations

The right-hand sides of the
transport equations for the proliferating, quiescent and dead densities `P`, `Q`, `D`,
`[K_B - K_Q - K_A - G₁] P + K_P Q`, `K_Q P - [K_P + K_D + G₂] Q` and
`[K_A + G₁] P + [K_D + G₂] Q - K_R D` (rates at `c` and `w`), add up to `K_B(c) P - K_R D`: the
transfer and death terms cancel, which with `P + Q + D = N` gives
`div v = (K_B(c) P - K_R D) / N`.

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 3, equations (6)–(9) and (12).
