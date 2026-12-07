# Pfr Outlet A

The plug-flow outlet concentration of `A` at residence time `τ` is
`(cAf + cBf) * cAf / (cAf + cBf * Real.exp (k * (cAf + cBf) * τ))`.
If the denominator vanishes, the value is `0` by the convention `x / 0 = 0`.
