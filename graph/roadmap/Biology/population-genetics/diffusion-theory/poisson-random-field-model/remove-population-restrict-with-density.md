# Removal integrates the density over the removed frequency

**Removal integrates the density over the removed frequency** (Gutenkunst, Hernandez,
Williamson and Bustamante 2009, Methods). Let `k` be one of `P + 1` populations and `ρ` a
measurable function from frequency vectors to `[0, ∞]`, the density with respect to Lebesgue
measure on the cube `[0, 1]^{P+1}`. Removing population `k` gives the measure on `[0, 1]^P` with
density `y ↦ ∫_{[0, 1]} ρ(Fin.insertNth k t y) dt`, the density integrated over the frequency
`x_k = t` of population `k`.
