# Gamete Field

Gamete-frequency vector field: at gamete frequencies `X`, the time derivative
of `X k g` is the selection term `X k g * (margFit - meanFit)`, plus the
recombination term `-sgn(g) * ρ * D_k` where `sgn` is `+1` on coupling gametes
(`A₁B₁`, `A₂B₂`) and `-1` on repulsion gametes (`A₁B₂`, `A₂B₁`), plus the
migration term `m k * (X (!k) g - X k g)`.
