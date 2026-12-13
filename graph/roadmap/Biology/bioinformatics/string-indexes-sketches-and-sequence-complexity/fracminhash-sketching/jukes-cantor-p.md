# Jukes Cantor P

For a branch of length `d ≥ 0` in substitutions per site, the Jukes–Cantor mismatch
probability is `3/4 · (1 - exp(-4d/3))` (§2.1.1). The formula extends to all real `d` and equals
`JukesCantor.pDiff 1 d i` for every initial base `i` (`jukesCantorP_eq_pDiff`).
