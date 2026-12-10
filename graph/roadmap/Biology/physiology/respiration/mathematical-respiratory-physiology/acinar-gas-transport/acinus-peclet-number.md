# Acinus Peclet Number

The acinus Péclet number `P_a = U Z * (Z_max - Z) * ductLength / D_air` at generation `Z`, with
last generation `Z_max`, mean air velocity `U Z` at generation `Z`, mean acinar duct length
`ductLength` and oxygen diffusivity `D_air` in air. Here `Z_max - Z` is natural-number subtraction,
which is `0` when `Z > Z_max`, and a quotient with zero denominator is read as `0`, so `P_a = 0`
when `D_air = 0`.

## Sources

- B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too small: A physical scale for the design of the mammalian pulmonary acinus", Proceedings of the National Academy of Sciences 99(16) (2002), 10411–10416, https://doi.org/10.1073/pnas.122352499, section "The Acinus Peclet Number and the Allometric Behavior of the Metabolic Rates".
