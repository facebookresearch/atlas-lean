# Bound Fraction

Fast-equilibrium bound fraction `b(t) = c(t) / (Kd + c(t))` of a channel
site with dissociation constant `Kd`, where `c` is the free membrane PIP2
density; the setting is `Kd > 0` and `c ≥ 0` (the formula is read with
`x / 0 = 0` outside it). Binding equilibrates fast compared with changes in `c`.
It is `MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill 1 Kd (c t)`, the Hill function with
exponent `1`.
